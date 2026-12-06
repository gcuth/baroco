import Baroco.Logic.Form

/-!
# Form parser

A reader writes a form as ASCII text in this grammar:

```
form  := imp ( "<->" imp )?
imp   := or ( "->" imp )?
or    := and ( "|" and )*
and   := un ( "&" un )*
un    := "~" un | ("all" | "ex") var ("," var)* "." form
       | ("box" | "dia") ("[" name "]")? un | atom
atom  := name "(" term ("," term)* ")" | name | term "=" term | term "!=" term
       | "(" form ")" | "true" | "false"
term  := name
```

A name is a letter followed by letters, digits and `_`. The keywords `all`,
`ex`, `box`, `dia`, `true` and `false` are not names.

`parse` reads a form against a signature. A name in term position is a
variable if an enclosing quantifier binds it, and a constant of the signature
otherwise, so every parsed form is closed. A name followed by `(`, or a name
that stands alone as a form, is a predicate of the signature and must have the
arity the signature declares. The body of a quantifier extends as far to the
right as it can.

Text that is not a form produces a `Fault` that locates the problem by
character index, from 0.

After `box` or `dia`, a name in square brackets selects a modality of the
signature. An operator without one uses the first modality. If the signature
declares no modality, a modal operator is an error.

Every grammar function descends one level per call, so a step count (`fuel`)
bounds the recursion. `parse` supplies enough fuel for any text: each call
uses one step, and at most seven calls happen between two tokens.
-/

namespace Baroco.Logic

/-- A token of form text. -/
inductive Tok where
  /-- A name: a predicate, a constant or a variable. -/
  | name (text : String)
  /-- A keyword: `all`, `ex`, `box`, `dia`, `true` or `false`. -/
  | word (text : String)
  /-- A mark: an operator, a bracket, a comma or a full stop. -/
  | mark (text : String)
  deriving DecidableEq, Repr

/-- A token with the index of its first character in the text. -/
structure Token where
  /-- The token. -/
  tok : Tok
  /-- Index of the token's first character, from 0. -/
  place : Nat
  deriving DecidableEq, Repr

/-- A fault in form text. -/
structure Fault where
  /-- Index of the character where the text stops being a form, from 0. -/
  place : Nat
  /-- What is wrong, as a sentence for the reader. -/
  message : String
  deriving DecidableEq, Repr

/-- The keywords of the form language. -/
def keywords : List String := ["all", "ex", "box", "dia", "true", "false"]

/-- Whether the character is an ASCII letter. -/
private def isLetter (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- Whether the character can follow the first letter of a name. -/
private def isNameChar (c : Char) : Bool := isLetter c || ('0' ≤ c && c ≤ '9') || c == '_'

/-- Whether the text is a name in the form language: an ASCII letter followed by ASCII
letters, digits and `_`, and not a keyword. Every symbol of a signature must be such a
name. -/
def isName (text : String) : Bool :=
  match text.toList with
  | first :: rest => isLetter first && rest.all isNameChar && !keywords.contains text
  | [] => false

/-- The token for a run of name characters that starts at `place`: a keyword or a name. -/
private def nameToken (place : Nat) (run : List Char) : Token :=
  let text := String.ofList run
  { tok := if keywords.contains text then .word text else .name text, place }

/-- The token for the name that ends just before `place`, whose characters `run` holds in
reverse; empty if `run` is empty. -/
private def ended (place : Nat) (run : List Char) : List Token :=
  if run.isEmpty then [] else [nameToken (place - run.length) run.reverse]

/-- Tokenizes the remaining characters. `place` is the index of the first of them, and `run`
holds, in reverse, the characters of a name still being read. -/
private def lexFrom (place : Nat) (run : List Char) : List Char → Except Fault (List Token)
  | [] => pure (ended place run)
  | '<' :: '-' :: '>' :: rest => do
    pure (ended place run ++ { tok := .mark "<->", place } :: (← lexFrom (place + 3) [] rest))
  | '-' :: '>' :: rest => do
    pure (ended place run ++ { tok := .mark "->", place } :: (← lexFrom (place + 2) [] rest))
  | '!' :: '=' :: rest => do
    pure (ended place run ++ { tok := .mark "!=", place } :: (← lexFrom (place + 2) [] rest))
  | c :: rest =>
    if isNameChar c && (!run.isEmpty || isLetter c) then lexFrom (place + 1) (c :: run) rest
    else if c == ' ' || c == '\t' || c == '\n' || c == '\r' then do
      pure (ended place run ++ (← lexFrom (place + 1) [] rest))
    else if "|&~(),.=[]".toList.contains c then do
      pure (ended place run ++
        { tok := .mark (String.singleton c), place } :: (← lexFrom (place + 1) [] rest))
    else throw { place, message := s!"The character \"{c}\" is no part of a form." }

/-- Tokenizes form text, or reports the first character that cannot occur in a form. -/
def lex (text : String) : Except Fault (List Token) := lexFrom 0 [] text.toList

/-- What the parser knows at a point in a form: the signature, and the variables bound by
the enclosing quantifiers, innermost first. -/
private structure Scope where
  /-- Signature of the form. -/
  sig : Signature
  /-- Names of the bound variables, innermost first. -/
  vars : List String := []

/-- The position just past the last character, where a fault at the end of the text is
reported. -/
private def endOf (text : String) : Nat := text.length

/-- The fault for a token the grammar does not expect, or for a premature end of text. -/
private def unexpected (stop : Nat) (needs : String) : List Token → Fault
  | [] => { place := stop, message := s!"The form ends where {needs} must come." }
  | token :: _ =>
    let found := match token.tok with
      | .name text | .word text | .mark text => text
    { place := token.place, message := s!"The form has \"{found}\" where {needs} must come." }

/-- Resolves a name to a term: a variable of an enclosing quantifier, otherwise a constant of
the signature. -/
private def termOf (scope : Scope) (name : String) (place : Nat) : Except Fault Term :=
  match scope.vars.idxOf? name, scope.sig.constIndex? name with
  | some index, _ => pure (.var index)
  | none, some index => pure (.const index)
  | none, none =>
    throw { place
            message := s!"The name \"{name}\" is no variable of a quantifier around it and no " ++
              "constant of the signature." }

/-- Resolves a predicate name applied to `count` arguments to its index in the signature,
and checks its arity. -/
private def predOf (scope : Scope) (name : String) (place count : Nat) : Except Fault Nat :=
  match scope.sig.predIndex? name with
  | none => throw { place, message := s!"The signature has no predicate \"{name}\"." }
  | some index =>
    let arity := (scope.sig.preds[index]?.map (·.arity)).getD 0
    if arity == count then pure index
    else
      throw { place
              message := s!"The predicate \"{name}\" has {arity} argument" ++
                (if arity == 1 then "" else "s") ++ s!" in the signature, and {count} here." }

/-- Parses the arguments of a predicate up to the closing bracket, starting just after the
opening bracket. Returns the terms and the tokens after the closing bracket. -/
private def arguments (scope : Scope) (stop : Nat) : List Token →
    Except Fault (List Term × List Token)
  | { tok := .name name, place } :: { tok := .mark ",", .. } :: rest => do
    let first ← termOf scope name place
    let (more, after) ← arguments scope stop rest
    pure (first :: more, after)
  | { tok := .name name, place } :: { tok := .mark ")", .. } :: rest => do
    pure ([← termOf scope name place], rest)
  | { tok := .name _, .. } :: rest => throw (unexpected stop "a comma or a closing bracket" rest)
  | tokens => throw (unexpected stop "the name of a term" tokens)

/-- Parses the variables of a quantifier up to its full stop. Returns the names and the
tokens after the full stop. -/
private def variables (stop : Nat) : List Token → Except Fault (List String × List Token)
  | { tok := .name name, .. } :: { tok := .mark ",", .. } :: rest => do
    let (more, after) ← variables stop rest
    pure (name :: more, after)
  | { tok := .name name, .. } :: { tok := .mark ".", .. } :: rest => pure ([name], rest)
  | { tok := .name _, .. } :: rest => throw (unexpected stop "a comma or a full stop" rest)
  | tokens => throw (unexpected stop "the name of a variable" tokens)

/-- The fault raised when the grammar runs out of fuel. `parse` supplies enough fuel, so no
text produces it. -/
private def tooDeep (stop : Nat) : Fault :=
  { place := stop, message := "The form has too many parts." }

mutual

/-- `form := imp ( "<->" imp )?` -/
private def formOf (scope : Scope) (stop : Nat) : Nat → List Token →
    Except Fault (Form × List Token)
  | 0, _ => throw (tooDeep stop)
  | fuel + 1, tokens => do
    let (left, rest) ← impOf scope stop fuel tokens
    match rest with
    | { tok := .mark "<->", .. } :: after => do
      let (right, last) ← impOf scope stop fuel after
      pure (.iff left right, last)
    | _ => pure (left, rest)

/-- `imp := or ( "->" imp )?` -/
private def impOf (scope : Scope) (stop : Nat) : Nat → List Token →
    Except Fault (Form × List Token)
  | 0, _ => throw (tooDeep stop)
  | fuel + 1, tokens => do
    let (left, rest) ← orOf scope stop fuel tokens
    match rest with
    | { tok := .mark "->", .. } :: after => do
      let (right, last) ← impOf scope stop fuel after
      pure (.imp left right, last)
    | _ => pure (left, rest)

/-- `or := and ( "|" and )*`, where `left` is the form parsed so far. -/
private def orTail (scope : Scope) (stop : Nat) (left : Form) : Nat → List Token →
    Except Fault (Form × List Token)
  | 0, _ => throw (tooDeep stop)
  | fuel + 1, tokens =>
    match tokens with
    | { tok := .mark "|", .. } :: after => do
      let (right, rest) ← andOf scope stop fuel after
      orTail scope stop (.or left right) fuel rest
    | _ => pure (left, tokens)

/-- `or := and ( "|" and )*` -/
private def orOf (scope : Scope) (stop : Nat) : Nat → List Token →
    Except Fault (Form × List Token)
  | 0, _ => throw (tooDeep stop)
  | fuel + 1, tokens => do
    let (left, rest) ← andOf scope stop fuel tokens
    orTail scope stop left fuel rest

/-- `and := un ( "&" un )*`, where `left` is the form parsed so far. -/
private def andTail (scope : Scope) (stop : Nat) (left : Form) : Nat → List Token →
    Except Fault (Form × List Token)
  | 0, _ => throw (tooDeep stop)
  | fuel + 1, tokens =>
    match tokens with
    | { tok := .mark "&", .. } :: after => do
      let (right, rest) ← unOf scope stop fuel after
      andTail scope stop (.and left right) fuel rest
    | _ => pure (left, tokens)

/-- `and := un ( "&" un )*` -/
private def andOf (scope : Scope) (stop : Nat) : Nat → List Token →
    Except Fault (Form × List Token)
  | 0, _ => throw (tooDeep stop)
  | fuel + 1, tokens => do
    let (left, rest) ← unOf scope stop fuel tokens
    andTail scope stop left fuel rest

/-- `un := "~" un | ("all" | "ex") var ("," var)* "." form | ("box" | "dia") ("[" name "]")? un
| atom` -/
private def unOf (scope : Scope) (stop : Nat) : Nat → List Token →
    Except Fault (Form × List Token)
  | 0, _ => throw (tooDeep stop)
  | fuel + 1, tokens =>
    match tokens with
    | { tok := .mark "~", .. } :: rest => do
      let (body, after) ← unOf scope stop fuel rest
      pure (.not body, after)
    | { tok := .word "all", place } :: rest => quantified scope stop fuel place .all rest
    | { tok := .word "ex", place } :: rest => quantified scope stop fuel place .ex rest
    | { tok := .word "box", place } :: rest => modal scope stop fuel place .box rest
    | { tok := .word "dia", place } :: rest => modal scope stop fuel place .dia rest
    | _ => atomOf scope stop fuel tokens

/-- Parses a quantified form from the tokens after the keyword `all` or `ex` at `place`.
The first variable gets the outermost quantifier. -/
private def quantified (scope : Scope) (stop : Nat) (fuel place : Nat) (bind : Form → Form)
    (tokens : List Token) : Except Fault (Form × List Token) := do
  let (names, rest) ← variables stop tokens
  if names.eraseDups.length != names.length then
    throw { place, message := "The quantifier binds one variable two times." }
  match fuel with
  | 0 => throw (tooDeep stop)
  | fuel + 1 => do
    let (body, after) ← formOf { scope with vars := names.reverse ++ scope.vars } stop fuel rest
    pure (names.foldr (fun _ inner => bind inner) body, after)

/-- Parses a modal form from the tokens after the keyword `box` or `dia` at `place`. A name
in square brackets selects a modality of the signature; without one, the operator uses the
first modality. -/
private def modal (scope : Scope) (stop : Nat) (fuel place : Nat) (wrap : Nat → Form → Form)
    (tokens : List Token) : Except Fault (Form × List Token) := do
  let (number, rest) ← match tokens with
    | { tok := .mark "[", .. } :: { tok := .name name, place } :: { tok := .mark "]", .. } ::
        rest =>
      match scope.sig.modalIndex? name with
      | some number => pure (number, rest)
      | none => throw { place, message := s!"The signature has no modality \"{name}\"." }
    | { tok := .mark "[", .. } :: { tok := .name _, .. } :: rest =>
      throw (unexpected stop "a closing square bracket" rest)
    | { tok := .mark "[", .. } :: rest => throw (unexpected stop "the name of a modality" rest)
    | rest =>
      if scope.sig.modals.isEmpty then
        throw { place, message := "The signature has no modality." }
      else pure (0, rest)
  match fuel with
  | 0 => throw (tooDeep stop)
  | fuel + 1 => do
    let (body, after) ← unOf scope stop fuel rest
    pure (wrap number body, after)

/-- `atom := name "(" term ("," term)* ")" | name | term "=" term | term "!=" term
| "(" form ")" | "true" | "false"` -/
private def atomOf (scope : Scope) (stop : Nat) : Nat → List Token →
    Except Fault (Form × List Token)
  | 0, _ => throw (tooDeep stop)
  | fuel + 1, tokens =>
    match tokens with
    | { tok := .mark "(", .. } :: rest => do
      let (inner, after) ← formOf scope stop fuel rest
      match after with
      | { tok := .mark ")", .. } :: last => pure (inner, last)
      | _ => throw (unexpected stop "a closing bracket" after)
    | { tok := .word "true", .. } :: rest => pure (Form.tru, rest)
    | { tok := .word "false", .. } :: rest => pure (.fls, rest)
    | { tok := .name name, place } :: { tok := .mark "(", .. } :: rest => do
      let (args, after) ← arguments scope stop rest
      pure (.atom (← predOf scope name place args.length) args, after)
    | { tok := .name left, place } :: { tok := .mark "=", .. } :: rest =>
      equation scope stop left place (fun a b => .eq a b) rest
    | { tok := .name left, place } :: { tok := .mark "!=", .. } :: rest =>
      equation scope stop left place Form.ne rest
    | { tok := .name name, place } :: rest => do
      pure (.atom (← predOf scope name place 0) [], rest)
    | _ => throw (unexpected stop "a form" tokens)

/-- Parses an equation or inequation from the tokens after its `=` or `!=`. -/
private def equation (scope : Scope) (stop : Nat) (left : String) (place : Nat)
    (make : Term → Term → Form) : List Token → Except Fault (Form × List Token)
  | { tok := .name right, place := other } :: rest => do
    pure (make (← termOf scope left place) (← termOf scope right other), rest)
  | tokens => throw (unexpected stop "the name of a term" tokens)

end

/-- Parses form text against a signature, or reports its fault. The result is closed and
fits the signature. -/
def parse (sig : Signature) (text : String) : Except Fault Form := do
  let tokens ← lex text
  let stop := endOf text
  let (form, rest) ← formOf { sig } stop (8 * (tokens.length + 1)) tokens
  match rest with
  | [] => pure form
  | token :: _ =>
    throw { place := token.place
            message := "The form ends before this place, and the text has more characters." }

end Baroco.Logic
