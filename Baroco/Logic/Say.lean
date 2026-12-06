import Baroco.Logic.FinModel
import Baroco.Sort

/-!
# Forms and models in words

`say` renders a form in controlled English through the signature's templates.
The text comes from the form, not from a reader's gloss, so a second reader
can compare it with the words of the source. This is the round-trip review of
a form.

Rendering rules:

* A predicate is its template with the terms in the argument places:
  `{0} caused {1}` gives `x caused y`.
* A variable takes the name of its quantifier: `x`, `y`, `z`, `u`, `v` and
  `w` from the outermost quantifier inwards, then `x7`, `x8` and so on. A
  constant takes its words.
* The quantifiers are `for each thing x: ...` and `for some thing x: ...`.
  The part after the colon runs to the end of the text, or to the closing
  bracket around the quantifier.
* The connectives are `if ..., then ...`, `... and ...`, `... or ...` and
  `... if and only if ...`. A part whose top is a binary connective or a
  quantifier is put in brackets.
* Negation is `it is not so that ...`. A negated equation is `x is not y`.
* A modal operator is its modality's template with the body's text in place
  of `{0}`: `the committee knows that {0}`.

`sayModel` describes a finite model in words through the templates: the names
of its elements, the element of each constant, and every atomic fact. The
elements are named `a`, `b`, `c` and so on. Anything the text does not list is
false in the model.

`sayKripke` describes the finite model of a modal step in words, as a Kripke
model (`Baroco.Logic.Modal`). Its elements are possible worlds named `w1`,
`w2` and so on. The text names the world of the step, the letters true in each
world, and, for each modality, the worlds accessible from each world.

Every function is total. A part of a form that the signature does not declare
is rendered as text that names its index.
-/

namespace Baroco.Logic

/-- Name of the variable bound by the quantifier at depth `level`, from 0 for the outermost
quantifier. -/
def variableName (level : Nat) : String :=
  (["x", "y", "z", "u", "v", "w"][level]?).getD s!"x{level + 1}"

/-- Name of element `thing` in the text of a model. -/
def thingName (thing : Nat) : String :=
  (["a", "b", "c", "d", "e", "f", "g", "h"][thing]?).getD s!"a{thing + 1}"

/-- The argument places of a template, in text order: `{0} caused {1}` has places 0 and 1. A
place is `{`, a decimal number and `}`, with the number written the way `fill` writes it:
without leading zeros, so `{01}` is not a place. -/
def placesOf (template : String) : List Nat :=
  go none template.toList
where
  /-- Collects the places in the remaining characters. The state holds the number of the
  place that an earlier `{` opened, and whether it has a digit yet. It is `none` unless such
  a `{`, followed only by digits so far, is still open. -/
  go : Option (Nat × Bool) → List Char → List Nat
    | _, [] => []
    | _, '{' :: rest => go (some (0, false)) rest
    | some (number, true), '}' :: rest => number :: go none rest
    | some (number, hasDigit), c :: rest =>
      if c.isDigit && !(hasDigit && number == 0) then
        go (some (number * 10 + (c.toNat - '0'.toNat), true)) rest
      else go none rest
    | none, _ :: rest => go none rest

/-- Fills a template: replaces every `{n}` with the text at index `n`. A place without a text
is left as it is. -/
def fill (template : String) (texts : List String) : String :=
  texts.zipIdx.foldl (fun done (text, index) => done.replace s!"\{{index}}" text) template

/-- Renders a term under `depth` quantifiers. -/
def sayTerm (sig : Signature) (depth : Nat) : Term → String
  | .var i => if i < depth then variableName (depth - 1 - i) else s!"the free variable {i - depth}"
  | .const c => (sig.consts[c]?.map (·.say)).getD s!"the constant {c}"

/-- Renders predicate `p` applied to the rendered arguments. -/
def sayAtom (sig : Signature) (p : Nat) (texts : List String) : String :=
  match sig.preds[p]? with
  | some pred => fill pred.say texts
  | none =>
    if texts.isEmpty then s!"the predicate {p} is true"
    else s!"the predicate {p} is true of {", ".intercalate texts}"

/-- Renders a modal operator of modality `m` around its rendered body, through the
modality's template for `necessary` or for `possible`. -/
def sayModal (sig : Signature) (necessary : Bool) (m : Nat) (body : String) : String :=
  match sig.modals[m]? with
  | some modality => fill (if necessary then modality.box else modality.dia) [body]
  | none =>
    s!"it is {if necessary then "necessary" else "possible"} for the modality {m} that {body}"

/-- Whether a form needs brackets as part of a larger form: its top is a binary connective or
a quantifier. -/
def Form.isCompound : Form → Bool
  | .imp .. | .and .. | .or .. | .iff .. | .all _ | .ex _ => true
  | .atom .. | .eq .. | .fls | .not _ | .box .. | .dia .. => false

/-- Puts the text of a part in brackets if the part is compound. -/
def bracketed (form : Form) (text : String) : String :=
  if form.isCompound then s!"({text})" else text

/-- Renders a form under `depth` quantifiers. -/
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

/-- Renders a form in controlled English through the templates of a signature. -/
def say (sig : Signature) (form : Form) : String := sayAt sig 0 form

/-- Joins names as an English list: `a`, `a and b`, `a, b and c`. An empty list is
`nothing`. -/
def listed (names : List String) : String :=
  match names.reverse with
  | [] => "nothing"
  | [only] => only
  | last :: before => s!"{", ".intercalate before.reverse} and {last}"

/-- Whether one row of numbers comes before another in dictionary order. -/
def rowBefore : List Nat → List Nat → Bool
  | [], [] => false
  | [], _ :: _ => true
  | _ :: _, [] => false
  | first :: rest, other :: others => first < other || (first == other && rowBefore rest others)

/-- Describes a finite model in sentences: the names of its elements, the element of every
constant of the signature, and every atomic fact in the tables of the signature's predicates.
A predicate's facts are sorted by their elements, without duplicates, so the text does not
reveal the order in which a search found the model. A table row of the wrong length, or with
a number outside the domain, is not a fact. -/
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

/-- Name of world `world` in the text of a Kripke model. -/
def worldName (world : Nat) : String := s!"w{world + 1}"

/-- Describes in sentences, as a Kripke model, the finite model of the first-order step that
translates a modal step. The elements of the model are possible worlds. The predicate of a
letter holds at the worlds where the letter is true; predicate `preds.length + m` is the
accessibility relation of modality `m`; and the constant just after the signature's
constants is the world of the step (`Signature.pose`). Facts appear in signature order, then
sorted by world, without duplicates. -/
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
