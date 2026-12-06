import Baroco.Logic.Form

/-!
# The parser of the forms

A reader gives a form as text in ASCII (the specification, section 11.3):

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

A name is a letter, and then letters, digits and the character `_`. The words
`all`, `ex`, `box`, `dia`, `true` and `false` are no names.

`parse` reads the text of a form for a signature. A name in the place of a
term is a variable if a quantifier around it binds this name, and a constant
of the signature if not. So the form of a text is closed. A name before `(`,
and a name that is a form of its own, is a predicate of the signature, with
the number of arguments that the signature gives it. The body of a quantifier
goes as far to the right as it can.

A text that is no form gives a fault with the place of the fault in the text:
the number of the character, from 0.

The parser reads the modal operators. A name in square brackets after `box`
or `dia` is the name of a modality of the signature, and the operator has the
number of this modality. An operator with no name has the first modality of
the signature. A signature with no modality has no modal form.

The functions of the grammar go down one level at each call, so a number of
steps bounds them (`fuel`). `parse` gives enough steps for each text: a
function uses one step, and at most seven functions run between two tokens.
-/

namespace Baroco.Logic

/-- A token of the text of a form. -/
inductive Tok where
  /-- A name: a predicate, a constant or a variable. -/
  | name (text : String)
  /-- A word of the language: `all`, `ex`, `box`, `dia`, `true` or `false`. -/
  | word (text : String)
  /-- A mark: an operator, a bracket, a comma or a full stop. -/
  | mark (text : String)
  deriving DecidableEq, Repr

/-- A token with the number of its first character in the text. -/
structure Token where
  /-- The token. -/
  tok : Tok
  /-- The number of the first character of the token, from 0. -/
  place : Nat
  deriving DecidableEq, Repr

/-- A fault of the text of a form. -/
structure Fault where
  /-- The number of the character at which the text is no form, from 0. -/
  place : Nat
  /-- What is wrong, as a sentence for a reader. -/
  message : String
  deriving DecidableEq, Repr

/-- The words of the language of the forms. -/
def keywords : List String := ["all", "ex", "box", "dia", "true", "false"]

/-- Is the character a letter of ASCII? -/
private def isLetter (c : Char) : Bool := ('a' ≤ c && c ≤ 'z') || ('A' ≤ c && c ≤ 'Z')

/-- Is the character a part of a name after its first letter? -/
private def isNameChar (c : Char) : Bool := isLetter c || ('0' ≤ c && c ≤ '9') || c == '_'

/-- Is the text a name of the language of the forms: a letter of ASCII, and then letters of
ASCII, digits and the character `_`, and no word of the language? A symbol of a signature is
such a name. -/
def isName (text : String) : Bool :=
  match text.toList with
  | first :: rest => isLetter first && rest.all isNameChar && !keywords.contains text
  | [] => false

/-- The token of a run of name characters that starts at `place`. -/
private def nameToken (place : Nat) (run : List Char) : Token :=
  let text := String.ofList run
  { tok := if keywords.contains text then .word text else .name text, place }

/-- The token of the name that ends before the place `place`, if `run` has its characters,
last character first. -/
private def ended (place : Nat) (run : List Char) : List Token :=
  if run.isEmpty then [] else [nameToken (place - run.length) run.reverse]

/-- The tokens of some characters. `place` is the number of the first of them, and `run` has
the characters of the name that ends before them, last character first. -/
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

/-- The tokens of the text of a form, or the fault of the first character that is no part of
a form. -/
def lex (text : String) : Except Fault (List Token) := lexFrom 0 [] text.toList

/-- What the parser knows at a place of a form: the signature, and the names of the
variables that the quantifiers around the place bind, innermost first. -/
private structure Scope where
  /-- The signature of the form. -/
  sig : Signature
  /-- The names of the bound variables, innermost first. -/
  vars : List String := []

/-- The place after the last token: the place of a fault at the end of a text. -/
private def endOf (text : String) : Nat := text.length

/-- The fault of a token that is not what the grammar needs, or of the end of the text. -/
private def unexpected (stop : Nat) (needs : String) : List Token → Fault
  | [] => { place := stop, message := s!"The form ends where {needs} must come." }
  | token :: _ =>
    let found := match token.tok with
      | .name text | .word text | .mark text => text
    { place := token.place, message := s!"The form has \"{found}\" where {needs} must come." }

/-- The term of a name: a variable of a quantifier around the place, or a constant of the
signature. -/
private def termOf (scope : Scope) (name : String) (place : Nat) : Except Fault Term :=
  match scope.vars.idxOf? name, scope.sig.constIndex? name with
  | some index, _ => pure (.var index)
  | none, some index => pure (.const index)
  | none, none =>
    throw { place
            message := s!"The name \"{name}\" is no variable of a quantifier around it and no " ++
              "constant of the signature." }

/-- The predicate of a name with a number of arguments, as its number in the signature. -/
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

/-- The terms of the arguments of a predicate, to the closing bracket, and the tokens after
this bracket. The tokens start after the opening bracket. -/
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

/-- The names of the variables of a quantifier, to its full stop, and the tokens after the
full stop. -/
private def variables (stop : Nat) : List Token → Except Fault (List String × List Token)
  | { tok := .name name, .. } :: { tok := .mark ",", .. } :: rest => do
    let (more, after) ← variables stop rest
    pure (name :: more, after)
  | { tok := .name name, .. } :: { tok := .mark ".", .. } :: rest => pure ([name], rest)
  | { tok := .name _, .. } :: rest => throw (unexpected stop "a comma or a full stop" rest)
  | tokens => throw (unexpected stop "the name of a variable" tokens)

/-- The fault of the grammar with no steps left. `parse` gives enough steps, so no text has
this fault. -/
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

/-- `or := and ( "|" and )*`, where `left` is the form of the parts before the tokens. -/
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

/-- `and := un ( "&" un )*`, where `left` is the form of the parts before the tokens. -/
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

/-- The form of a quantifier, from the tokens after the word `all` or `ex` at `place`. The
first variable has the outermost quantifier. -/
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

/-- The form of a modal operator, from the tokens after the word `box` or `dia` at `place`.
A name in square brackets is the name of a modality of the signature. An operator with no
name has the first modality of the signature. -/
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

/-- The form of two terms with `=` or `!=` between them, from the tokens after this mark. -/
private def equation (scope : Scope) (stop : Nat) (left : String) (place : Nat)
    (make : Term → Term → Form) : List Token → Except Fault (Form × List Token)
  | { tok := .name right, place := other } :: rest => do
    pure (make (← termOf scope left place) (← termOf scope right other), rest)
  | tokens => throw (unexpected stop "the name of a term" tokens)

end

/-- The form of a text for a signature, or the fault of the text. The form is closed, and it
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
