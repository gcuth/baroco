/-!
# Terms, forms and signatures

The language of the forms is first-order logic with equality (the
specification, sections 11.3 to 11.5). A reader gives the form of a
proposition as text. The parser (`Baroco.Logic.Parse`) makes a `Form` from
this text, and each check of the logic reads the `Form`.

A form has no names. A variable is a de Bruijn index: the number of
quantifiers between the variable and the quantifier that binds it. A
predicate and a constant are the numbers of their declarations in the
signature. So two forms that differ only in the names of their bound
variables are one form.

The modal operators `box` and `dia` are forms too. `Baroco.Logic.Modal` has
their meaning: the truth of a form at a world of a Kripke model.

A signature declares the predicates and the constants of the forms of one
reading. A predicate has a number of arguments and a template that says it in
English, such as `{0} caused {1}`. A constant has the words that name its
thing.
-/

namespace Baroco.Logic

/-- A term of a form. -/
inductive Term where
  /-- A variable, as a de Bruijn index: the variable of the innermost quantifier has the
  index 0. -/
  | var (i : Nat)
  /-- A constant, as the number of its declaration in the signature. -/
  | const (c : Nat)
  deriving DecidableEq, Repr

/-- A form: a formula of first-order logic with equality, and with modal operators. -/
inductive Form where
  /-- A predicate, as the number of its declaration in the signature, with its arguments. -/
  | atom (p : Nat) (args : List Term)
  /-- The two terms are one thing. -/
  | eq (a b : Term)
  /-- The form that is never true. -/
  | fls
  /-- If the first form is true, the second one is true. -/
  | imp (a b : Form)
  /-- The two forms are true. -/
  | and (a b : Form)
  /-- One of the two forms is true, or the two are. -/
  | or (a b : Form)
  /-- The form is not true. -/
  | not (a : Form)
  /-- The two forms are true together, or false together. -/
  | iff (a b : Form)
  /-- The body is true of each thing. The body has one variable more. -/
  | all (body : Form)
  /-- The body is true of one thing at least. The body has one variable more. -/
  | ex (body : Form)
  /-- The form is necessary, for the modality with the number `m`. -/
  | box (m : Nat) (a : Form)
  /-- The form is possible, for the modality with the number `m`. -/
  | dia (m : Nat) (a : Form)
  deriving DecidableEq, Repr

namespace Form

/-- The form that is always true. -/
def tru : Form := .not .fls

/-- The form that says that two terms are two things. -/
def ne (a b : Term) : Form := .not (.eq a b)

/-- The number of the operators, the quantifiers and the atoms of a form. -/
def size : Form → Nat
  | .atom .. | .eq .. | .fls => 1
  | .not a | .all a | .ex a | .box _ a | .dia _ a => a.size + 1
  | .imp a b | .and a b | .or a b | .iff a b => a.size + b.size + 1

/-- Does the form have a modal operator? -/
def isModal : Form → Bool
  | .atom .. | .eq .. | .fls => false
  | .box .. | .dia .. => true
  | .not a | .all a | .ex a => a.isModal
  | .imp a b | .and a b | .or a b | .iff a b => a.isModal || b.isModal

/-- The numbers of the modalities of the modal operators of a form, in the order of the
form. A modality with two operators is there two times. -/
def modalities : Form → List Nat
  | .atom .. | .eq .. | .fls => []
  | .box m a | .dia m a => m :: a.modalities
  | .not a | .all a | .ex a => a.modalities
  | .imp a b | .and a b | .or a b | .iff a b => a.modalities ++ b.modalities

end Form

/-- Is a term closed below `depth` quantifiers: is it a constant, or a variable that one of
these quantifiers binds? -/
def Term.isClosedBelow (depth : Nat) : Term → Bool
  | .var i => i < depth
  | .const _ => true

/-- Is each variable of a form bound, if `depth` quantifiers are around the form? -/
def Form.isClosedBelow (depth : Nat) : Form → Bool
  | .atom _ args => args.all (·.isClosedBelow depth)
  | .eq a b => a.isClosedBelow depth && b.isClosedBelow depth
  | .fls => true
  | .not a | .box _ a | .dia _ a => a.isClosedBelow depth
  | .all a | .ex a => a.isClosedBelow (depth + 1)
  | .imp a b | .and a b | .or a b | .iff a b => a.isClosedBelow depth && b.isClosedBelow depth

/-- Is the form closed: is each of its variables bound by a quantifier of the form? -/
def Form.isClosed (form : Form) : Bool := form.isClosedBelow 0

/-- A predicate of a signature. -/
structure Pred where
  /-- The symbol, such as `Causes`. -/
  name : String
  /-- The number of the arguments. -/
  arity : Nat
  /-- The template that says the predicate in English: `{0} caused {1}`. The text `{n}` is
  the place of the argument with the number `n`. -/
  say : String
  deriving DecidableEq, Repr

/-- A constant of a signature. -/
structure Const where
  /-- The symbol, such as `socrates`. -/
  name : String
  /-- The words that name the thing in English: `Socrates`. -/
  say : String
  deriving DecidableEq, Repr

/-- A condition on the frames of a modality: a property of its relation of accessibility. -/
inductive Frame where
  /-- No condition. -/
  | k
  /-- Each world is possible from itself. -/
  | t
  /-- The condition of `T`, and each world that is possible from a possible world is
  possible. -/
  | s4
  /-- The condition of `S4`, and a world is possible from each world that is possible from
  it. -/
  | s5
  /-- Each world has a possible world, the relation is transitive, and two worlds that are
  possible from one world are possible from each other. -/
  | kd45
  deriving DecidableEq, Repr

namespace Frame

/-- Each condition, in the order of the specification. -/
def all : List Frame := [.k, .t, .s4, .s5, .kd45]

/-- The name of a condition. -/
def name : Frame → String
  | .k => "K"
  | .t => "T"
  | .s4 => "S4"
  | .s5 => "S5"
  | .kd45 => "KD45"

/-- The condition with the name `name`. -/
def parse (name : String) : Option Frame := all.find? (·.name == name)

end Frame

/-- A modality of a signature: one sense of `necessary` and `possible`, such as what a
person knows, or what a rule requires. -/
structure Modality where
  /-- The name, such as `know`. -/
  name : String
  /-- The frame condition of the modality: an assumption of each verdict about a form with
  the modality. -/
  frame : Frame
  /-- The template that says in English that a thing is necessary in this sense: `the
  committee knows that {0}`. The text `{0}` is the place of the thing. -/
  box : String
  /-- The template that says in English that a thing is possible in this sense: `for all
  that the committee knows, {0}`. -/
  dia : String
  deriving DecidableEq, Repr

/-- A signature: the predicates, the constants and the modalities of the forms of one
reading. A form names a predicate, a constant and a modality by its number in these lists,
from 0. -/
structure Signature where
  /-- The predicates. -/
  preds : List Pred := []
  /-- The constants. -/
  consts : List Const := []
  /-- The modalities. -/
  modals : List Modality := []
  deriving DecidableEq, Repr

namespace Signature

/-- The number of the predicate with the symbol `name`, if the signature has one. -/
def predIndex? (sig : Signature) (name : String) : Option Nat :=
  sig.preds.findIdx? (·.name == name)

/-- The number of the constant with the symbol `name`, if the signature has one. -/
def constIndex? (sig : Signature) (name : String) : Option Nat :=
  sig.consts.findIdx? (·.name == name)

/-- The number of the modality with the name `name`, if the signature has one. -/
def modalIndex? (sig : Signature) (name : String) : Option Nat :=
  sig.modals.findIdx? (·.name == name)

/-- The frame conditions of the modalities, in the order of their numbers. -/
def frames (sig : Signature) : List Frame := sig.modals.map (·.frame)

/-- The symbols of a signature: those of the predicates, and then those of the constants. -/
def symbols (sig : Signature) : List String :=
  sig.preds.map (·.name) ++ sig.consts.map (·.name)

end Signature

/-- The symbols of a form in a signature: the names of its predicates and of its constants,
in the order of the form, each one time. A predicate is before the constants of its
arguments. A number with no declaration in the signature has no name. -/
def Form.symbols (sig : Signature) (form : Form) : List String :=
  (go form).eraseDups
where
  /-- The name of the constant of a term. -/
  ofTerm : Term → List String
    | .var _ => []
    | .const c => (sig.consts[c]?.map (·.name)).toList
  /-- The names of the symbols of a form, in the order of the form, with repetition. -/
  go : Form → List String
    | .atom p args => (sig.preds[p]?.map (·.name)).toList ++ args.flatMap ofTerm
    | .eq a b => ofTerm a ++ ofTerm b
    | .fls => []
    | .not a | .all a | .ex a | .box _ a | .dia _ a => go a
    | .imp a b | .and a b | .or a b | .iff a b => go a ++ go b

/-- A term with other numbers of its constants: the constant `c` becomes the constant
`const c`. -/
def Term.rename (const : Nat → Nat) : Term → Term
  | .var i => .var i
  | .const c => .const (const c)

/-- A form with other numbers of its symbols: the predicate `p` becomes the predicate
`pred p`, and the constant `c` becomes the constant `const c`. With a function that gives one
number to two symbols, the form reads the two as one symbol. -/
def Form.rename (pred const : Nat → Nat) : Form → Form
  | .atom p args => .atom (pred p) (args.map (Term.rename const))
  | .eq a b => .eq (a.rename const) (b.rename const)
  | .fls => .fls
  | .imp a b => .imp (a.rename pred const) (b.rename pred const)
  | .and a b => .and (a.rename pred const) (b.rename pred const)
  | .or a b => .or (a.rename pred const) (b.rename pred const)
  | .not a => .not (a.rename pred const)
  | .iff a b => .iff (a.rename pred const) (b.rename pred const)
  | .all body => .all (body.rename pred const)
  | .ex body => .ex (body.rename pred const)
  | .box m a => .box m (a.rename pred const)
  | .dia m a => .dia m (a.rename pred const)

/-- Does a term fit a signature: is it a variable, or a constant that the signature
declares? -/
def Term.fits (sig : Signature) : Term → Bool
  | .var _ => true
  | .const c => c < sig.consts.length

/-- Does a form fit a signature: does the signature declare each predicate of the form with
the number of arguments that the form gives it, and each constant of the form? -/
def Form.fits (sig : Signature) : Form → Bool
  | .atom p args => (sig.preds[p]?.any (·.arity == args.length)) && args.all (·.fits sig)
  | .eq a b => a.fits sig && b.fits sig
  | .fls => true
  | .not a | .all a | .ex a | .box _ a | .dia _ a => a.fits sig
  | .imp a b | .and a b | .or a b | .iff a b => a.fits sig && b.fits sig

end Baroco.Logic
