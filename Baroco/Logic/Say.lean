import Baroco.Logic.FinModel
import Baroco.Sort

/-!
# Forms and models in words

`say` gives a form in controlled English, from the templates of the signature
(the specification, section 11.8). The text comes from the form and not from
the gloss of a reader, so a second reader can compare it with the words of
the text: this is the round-trip review of a form.

The rules of the text:

* A predicate is its template with the terms in the places of the arguments:
  `{0} caused {1}` gives `x caused y`.
* A variable has the name of its quantifier. The names are `x`, `y`, `z`,
  `u`, `v` and `w` from the outermost quantifier inwards, and then `x7`,
  `x8` and so on. A constant has its words.
* `for each thing x: ...` and `for some thing x: ...` are the quantifiers.
  The part after the colon goes to the end of the text, or to the closing
  bracket around the quantifier.
* `if ..., then ...`, `... and ...`, `... or ...` and
  `... if and only if ...` are the connectives. A part that has a connective
  or a quantifier of its own is in brackets.
* `it is not so that ...` is the denial. The denial of an equation is
  `x is not y`.
* A modal operator is the template of its modality, with the text of its
  body in the place `{0}`: `the committee knows that {0}`.

`sayModel` gives a finite model in words: the names of its things, the thing
of each constant, and each atomic fact, with the templates. The things have
the names `a`, `b`, `c` and so on. What the text does not list is false in
the model.

`sayKripke` gives the finite model of a modal step in words: a Kripke model
(`Baroco.Logic.Modal`). Its things are possible worlds, with the names `w1`,
`w2` and so on. The text names the world of the step, the letters that are
true in each world, and the worlds that are possible from each world for
each modality.

Each function is total. A part of a form that the signature does not have
gets a text that names its number.
-/

namespace Baroco.Logic

/-- The name of the variable of the quantifier at the depth `level`, from 0 for the
outermost quantifier. -/
def variableName (level : Nat) : String :=
  (["x", "y", "z", "u", "v", "w"][level]?).getD s!"x{level + 1}"

/-- The name of the thing with the number `thing` in the text of a model. -/
def thingName (thing : Nat) : String :=
  (["a", "b", "c", "d", "e", "f", "g", "h"][thing]?).getD s!"a{thing + 1}"

/-- The numbers of the places of a template, in the order of the text: `{0} caused {1}` has
the places 0 and 1. A place is `{`, a number in decimal digits and `}`. The number is as
`fill` writes it: it has no zero before its first digit, so `{01}` is no place. -/
def placesOf (template : String) : List Nat :=
  go none template.toList
where
  /-- The places in some characters. The state has the number of the place that started
  before them, and whether the place has a digit: there is no state if no `{` with the
  digits of a number only is before them. -/
  go : Option (Nat × Bool) → List Char → List Nat
    | _, [] => []
    | _, '{' :: rest => go (some (0, false)) rest
    | some (number, true), '}' :: rest => number :: go none rest
    | some (number, hasDigit), c :: rest =>
      if c.isDigit && !(hasDigit && number == 0) then
        go (some (number * 10 + (c.toNat - '0'.toNat), true)) rest
      else go none rest
    | none, _ :: rest => go none rest

/-- A template with texts in the places of its arguments: `{n}` is the place of the text with
the number `n`. A place with no text stays. -/
def fill (template : String) (texts : List String) : String :=
  texts.zipIdx.foldl (fun done (text, index) => done.replace s!"\{{index}}" text) template

/-- The text of a term with `depth` quantifiers around it. -/
def sayTerm (sig : Signature) (depth : Nat) : Term → String
  | .var i => if i < depth then variableName (depth - 1 - i) else s!"the free variable {i - depth}"
  | .const c => (sig.consts[c]?.map (·.say)).getD s!"the constant {c}"

/-- The text of a predicate with the texts of its arguments. -/
def sayAtom (sig : Signature) (p : Nat) (texts : List String) : String :=
  match sig.preds[p]? with
  | some pred => fill pred.say texts
  | none =>
    if texts.isEmpty then s!"the predicate {p} is true"
    else s!"the predicate {p} is true of {", ".intercalate texts}"

/-- The text of a modal operator of the modality with the number `m` around the text of its
body: the template of the modality for a thing that is necessary, or for a thing that is
possible. -/
def sayModal (sig : Signature) (necessary : Bool) (m : Nat) (body : String) : String :=
  match sig.modals[m]? with
  | some modality => fill (if necessary then modality.box else modality.dia) [body]
  | none =>
    s!"it is {if necessary then "necessary" else "possible"} for the modality {m} that {body}"

/-- Does the text of a form need brackets as a part of a connective: has the form a
connective with two parts, or a quantifier, at its top? -/
def Form.isCompound : Form → Bool
  | .imp .. | .and .. | .or .. | .iff .. | .all _ | .ex _ => true
  | .atom .. | .eq .. | .fls | .not _ | .box .. | .dia .. => false

/-- The text of a part of a connective: in brackets if the part is compound. -/
def bracketed (form : Form) (text : String) : String :=
  if form.isCompound then s!"({text})" else text

/-- The text of a form with `depth` quantifiers around it. -/
def sayAt (sig : Signature) : Nat → Form → String
  | depth, .atom p args => sayAtom sig p (args.map (sayTerm sig depth))
  | depth, .eq a b => s!"{sayTerm sig depth a} is {sayTerm sig depth b}"
  | _, .fls => "a contradiction is true"
  | depth, .not (.eq a b) => s!"{sayTerm sig depth a} is not {sayTerm sig depth b}"
  | _, .not .fls => "no contradiction is true"
  | depth, .not a => s!"it is not so that {bracketed a (sayAt sig depth a)}"
  | depth, .imp a b =>
    s!"if {bracketed a (sayAt sig depth a)}, then {bracketed b (sayAt sig depth b)}"
  | depth, .and a b => s!"{bracketed a (sayAt sig depth a)} and {bracketed b (sayAt sig depth b)}"
  | depth, .or a b => s!"{bracketed a (sayAt sig depth a)} or {bracketed b (sayAt sig depth b)}"
  | depth, .iff a b =>
    s!"{bracketed a (sayAt sig depth a)} if and only if {bracketed b (sayAt sig depth b)}"
  | depth, .all body => s!"for each thing {variableName depth}: {sayAt sig (depth + 1) body}"
  | depth, .ex body => s!"for some thing {variableName depth}: {sayAt sig (depth + 1) body}"
  | depth, .box m a => sayModal sig true m (bracketed a (sayAt sig depth a))
  | depth, .dia m a => sayModal sig false m (bracketed a (sayAt sig depth a))

/-- A form in controlled English, with the templates of a signature. -/
def say (sig : Signature) (form : Form) : String := sayAt sig 0 form

/-- The names of some things as a list in words: `a`, `a and b`, `a, b and c`. -/
def listed (names : List String) : String :=
  match names.reverse with
  | [] => "nothing"
  | [only] => only
  | last :: before => s!"{", ".intercalate before.reverse} and {last}"

/-- Is a row of numbers before another row, in the order of a dictionary? -/
def rowBefore : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | first :: rest, other :: others => first < other || (first == other && rowBefore rest others)

/-- A finite model in words, as sentences: the names of its things, the thing of each
constant of the signature, and each atomic fact of the tables of the predicates of the
signature. The facts of a predicate are in the order of their things, each one time, so the
text does not show the order in which a search found the model. A row of a table with a
number that is no thing of the model is no fact. -/
def sayModel (sig : Signature) (M : FinModel) : List String :=
  let count := M.n + 1
  let things := (List.range count).map thingName
  let head :=
    if count == 1 then s!"The situation has one thing: {listed things}."
    else s!"The situation has {count} things: {listed things}."
  let constants := sig.consts.zipIdx.map fun (const, index) =>
    s!"{const.say} is {thingName (M.thing index).val}."
  let facts := sig.preds.zipIdx.flatMap fun (pred, index) =>
    (sortBy rowBefore ((M.table index).eraseDups.filter fun row =>
      row.length == pred.arity && row.all (· < count))).map
      fun row => fill pred.say (row.map thingName) ++ "."
  [head] ++ constants ++ facts ++ ["Each other atomic statement is false."]

/-- The name of the world with the number `world` in the text of a Kripke model. -/
def worldName (world : Nat) : String := s!"w{world + 1}"

/-- The finite model of the first-order step of a modal step, in words, as sentences: a
Kripke model. A thing of the model is a possible world. The predicate of a letter says in
which worlds the letter is true, the predicate after the predicates of the signature with
the number `m` is the relation of the modality `m`, and the constant after the constants of
the signature is the world of the step (`Signature.pose`). The facts are in the order of the
signature and then of their worlds, each one time. -/
def sayKripke (sig : Signature) (M : FinModel) : List String :=
  let count := M.n + 1
  let worlds := (List.range count).map worldName
  let head :=
    if count == 1 then s!"The situation has one possible world: {listed worlds}."
    else s!"The situation has {count} possible worlds: {listed worlds}."
  let rows (pred arity : Nat) : List (List Nat) :=
    sortBy rowBefore ((M.table pred).eraseDups.filter fun row =>
      row.length == arity && row.all (· < count))
  let letters := sig.preds.zipIdx.flatMap fun (pred, index) =>
    if pred.arity != 0 then [] else
      (rows index 1).flatMap fun row =>
        row.map fun world => s!"In the world {worldName world}, {fill pred.say []}."
  let relations := sig.modals.zipIdx.flatMap fun (modality, index) =>
    (rows (sig.preds.length + index) 2).filterMap fun
      | [start, target] =>
        some <| s!"For the modality {modality.name}, the world {worldName target} is " ++
          s!"possible from the world {worldName start}."
      | _ => none
  [head, s!"The step is about the world {worldName (M.thing sig.consts.length).val}."] ++
    letters ++ relations ++
    ["Each other letter is false in each world, and no other world is possible from a world."]

end Baroco.Logic
