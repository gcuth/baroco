/-!
# Terms, forms and signatures

Forms are written in first-order logic with equality, extended with modal
operators. A reader writes the form of a proposition as text; the parser
(`Baroco.Logic.Parse`) turns that text into a `Form`, and every check in the
logic works on the `Form`.

A form contains no names. A variable is a de Bruijn index: the number of
quantifiers between the variable and the quantifier that binds it. Predicates
and constants are indices into the signature. So two forms that differ only in
the names of their bound variables are the same form.

The modal operators `box` and `dia` are ordinary constructors.
`Baroco.Logic.Modal` gives them their meaning: truth at a world of a Kripke
model.

A signature declares the predicates, constants and modalities that the forms
of one reading use. A predicate has an arity and an English template such as
`{0} caused {1}`; a constant has the words that name it; a modality has a
frame condition and templates for `necessary` and `possible`.
-/

namespace Baroco.Logic

/-- A term of a form. -/
inductive Term where
  /-- A variable, as a de Bruijn index: the variable bound by the innermost quantifier has
  index 0. -/
  | var (i : Nat)
  /-- A constant, as the index of its declaration in the signature. -/
  | const (c : Nat)
  deriving DecidableEq, Repr

/-- A form: a formula of first-order logic with equality and modal operators. -/
inductive Form where
  /-- A predicate, as the index of its declaration in the signature, applied to its
  arguments. -/
  | atom (p : Nat) (args : List Term)
  /-- Both terms denote the same thing. -/
  | eq (a b : Term)
  /-- The form that is never true. -/
  | fls
  /-- If the first form is true, so is the second. -/
  | imp (a b : Form)
  /-- Both forms are true. -/
  | and (a b : Form)
  /-- At least one of the forms is true. -/
  | or (a b : Form)
  /-- The form is not true. -/
  | not (a : Form)
  /-- Both forms are true, or both are false. -/
  | iff (a b : Form)
  /-- The body is true of everything. The body binds one more variable. -/
  | all (body : Form)
  /-- The body is true of at least one thing. The body binds one more variable. -/
  | ex (body : Form)
  /-- The form is necessary, for modality `m`. -/
  | box (m : Nat) (a : Form)
  /-- The form is possible, for modality `m`. -/
  | dia (m : Nat) (a : Form)
  deriving DecidableEq, Repr

namespace Form

/-- The form that is always true. -/
def tru : Form := .not .fls

/-- The form that says two terms denote different things. -/
def ne (a b : Term) : Form := .not (.eq a b)

/-- Number of operators, quantifiers and atoms in a form. -/
def size : Form → Nat
  | .atom .. | .eq .. | .fls => 1
  | .not a | .all a | .ex a | .box _ a | .dia _ a => a.size + 1
  | .imp a b | .and a b | .or a b | .iff a b => a.size + b.size + 1

/-- Whether the form contains a modal operator. -/
def isModal : Form → Bool
  | .atom .. | .eq .. | .fls => false
  | .box .. | .dia .. => true
  | .not a | .all a | .ex a => a.isModal
  | .imp a b | .and a b | .or a b | .iff a b => a.isModal || b.isModal

/-- The modality of every modal operator in a form, in the order they occur. A modality
appears once per operator, so it can appear more than once. -/
def modalities : Form → List Nat
  | .atom .. | .eq .. | .fls => []
  | .box m a | .dia m a => m :: a.modalities
  | .not a | .all a | .ex a => a.modalities
  | .imp a b | .and a b | .or a b | .iff a b => a.modalities ++ b.modalities

end Form

/-- Whether a term is closed under `depth` quantifiers: it is a constant, or a variable that
one of those quantifiers binds. -/
def Term.isClosedBelow (depth : Nat) : Term → Bool
  | .var i => i < depth
  | .const _ => true

/-- Whether every variable of a form is bound when the form sits under `depth`
quantifiers. -/
def Form.isClosedBelow (depth : Nat) : Form → Bool
  | .atom _ args => args.all (·.isClosedBelow depth)
  | .eq a b => a.isClosedBelow depth && b.isClosedBelow depth
  | .fls => true
  | .not a | .box _ a | .dia _ a => a.isClosedBelow depth
  | .all a | .ex a => a.isClosedBelow (depth + 1)
  | .imp a b | .and a b | .or a b | .iff a b => a.isClosedBelow depth && b.isClosedBelow depth

/-- Whether the form is closed: every variable is bound by a quantifier inside it. -/
def Form.isClosed (form : Form) : Bool := form.isClosedBelow 0

/-- A predicate of a signature. -/
structure Pred where
  /-- Symbol, such as `Causes`. -/
  name : String
  /-- Number of arguments. -/
  arity : Nat
  /-- English template for the predicate, such as `{0} caused {1}`. The text `{n}` marks
  where argument `n` goes. -/
  say : String
  deriving DecidableEq, Repr

/-- A constant of a signature. -/
structure Const where
  /-- Symbol, such as `socrates`. -/
  name : String
  /-- English words that name the thing, such as `Socrates`. -/
  say : String
  deriving DecidableEq, Repr

/-- A frame condition of a modality: a property of its accessibility relation. -/
inductive Frame where
  /-- No condition. -/
  | k
  /-- Every world is accessible from itself (reflexive). -/
  | t
  /-- As `T`, and a world accessible from an accessible world is itself accessible
  (transitive). -/
  | s4
  /-- As `S4`, and every world is accessible from each world it can access (symmetric). -/
  | s5
  /-- Every world can access some world (serial), the relation is transitive, and two
  worlds accessible from the same world can access each other (euclidean). -/
  | kd45
  deriving DecidableEq, Repr

namespace Frame

/-- Every frame condition, in the order K, T, S4, S5, KD45. -/
def all : List Frame := [.k, .t, .s4, .s5, .kd45]

/-- Name of a frame condition. -/
def name : Frame → String
  | .k => "K"
  | .t => "T"
  | .s4 => "S4"
  | .s5 => "S5"
  | .kd45 => "KD45"

/-- The frame condition with the given name. -/
def parse (name : String) : Option Frame := all.find? (·.name == name)

end Frame

/-- A modality of a signature: one sense of `necessary` and `possible`, such as what a
person knows or what a rule requires. -/
structure Modality where
  /-- Name, such as `know`. -/
  name : String
  /-- Frame condition of the modality. Every verdict about a form that uses the modality
  assumes it. -/
  frame : Frame
  /-- English template for `necessary` in this sense, such as `the committee knows that
  {0}`. The text `{0}` marks where the embedded claim goes. -/
  box : String
  /-- English template for `possible` in this sense, such as `for all that the committee
  knows, {0}`. -/
  dia : String
  deriving DecidableEq, Repr

/-- A signature: the predicates, constants and modalities used by the forms of one reading.
A form refers to each of them by its index in these lists, from 0. -/
structure Signature where
  /-- The predicates. -/
  preds : List Pred := []
  /-- The constants. -/
  consts : List Const := []
  /-- The modalities. -/
  modals : List Modality := []
  deriving DecidableEq, Repr

namespace Signature

/-- Index of the predicate with the given symbol, if the signature declares one. -/
def predIndex? (sig : Signature) (name : String) : Option Nat :=
  sig.preds.findIdx? (·.name == name)

/-- Index of the constant with the given symbol, if the signature declares one. -/
def constIndex? (sig : Signature) (name : String) : Option Nat :=
  sig.consts.findIdx? (·.name == name)

/-- Index of the modality with the given name, if the signature declares one. -/
def modalIndex? (sig : Signature) (name : String) : Option Nat :=
  sig.modals.findIdx? (·.name == name)

/-- The frame conditions of the modalities, in index order. -/
def frames (sig : Signature) : List Frame := sig.modals.map (·.frame)

/-- All symbols of a signature: the predicates, then the constants. -/
def symbols (sig : Signature) : List String :=
  sig.preds.map (·.name) ++ sig.consts.map (·.name)

end Signature

/-- The symbols a form uses: the names of its predicates and constants, in the order they
occur, without duplicates. A predicate comes before the constants among its arguments. An
index that the signature does not declare is skipped. -/
def Form.symbols (sig : Signature) (form : Form) : List String :=
  (go form).eraseDups
where
  /-- Name of the constant in a term, if any. -/
  ofTerm : Term → List String
    | .var _ => []
    | .const c => (sig.consts[c]?.map (·.name)).toList
  /-- Names of the symbols in a form, in order, with duplicates. -/
  go : Form → List String
    | .atom p args => (sig.preds[p]?.map (·.name)).toList ++ args.flatMap ofTerm
    | .eq a b => ofTerm a ++ ofTerm b
    | .fls => []
    | .not a | .all a | .ex a | .box _ a | .dia _ a => go a
    | .imp a b | .and a b | .or a b | .iff a b => go a ++ go b

/-- Renumbers the constants of a term: constant `c` becomes constant `const c`. -/
def Term.rename (const : Nat → Nat) : Term → Term
  | .var i => .var i
  | .const c => .const (const c)

/-- Renumbers the symbols of a form: predicate `p` becomes predicate `pred p`, and constant
`c` becomes constant `const c`. A function that maps two symbols to the same index merges
them into one symbol. -/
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

/-- Whether a term fits a signature: it is a variable, or a constant that the signature
declares. -/
def Term.fits (sig : Signature) : Term → Bool
  | .var _ => true
  | .const c => c < sig.consts.length

/-- Whether a form fits a signature: the signature declares every constant of the form, and
every predicate with the number of arguments the form applies it to. -/
def Form.fits (sig : Signature) : Form → Bool
  | .atom p args => (sig.preds[p]?.any (·.arity == args.length)) && args.all (·.fits sig)
  | .eq a b => a.fits sig && b.fits sig
  | .fls => true
  | .not a | .all a | .ex a | .box _ a | .dia _ a => a.fits sig
  | .imp a b | .and a b | .or a b | .iff a b => a.fits sig && b.fits sig

end Baroco.Logic
