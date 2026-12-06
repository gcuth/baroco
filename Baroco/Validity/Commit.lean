import Baroco.State.Walk
import Baroco.Validity.Steps

/-!
# Consistency of the author's commitments

The author of a text is committed to every proposition that the text asserts or denies outside
a supposition. A text that commits its author to propositions that no situation makes all true
has a fault, and the forms of those propositions show it. `commitmentsOf` runs the consistency
check of the verdict procedure (`Baroco.Logic.consistencyOf`) on these forms. A model shows
that the commitments are consistent; the truth table, or a proof that Lean checked, shows that
they entail the form that is never true.

Forms that have a modal operator and use letters only are read over Kripke models: the
procedure reads them as the reading's signature poses them (`Baroco.Logic.Signature.pose`),
and the answer takes the frame conditions of their modalities as assumptions.

The commitments are those in a reader's state at the end of the text (`Baroco.State.trace`);
this state is the same for every profile. Only commitments to propositions with a form count,
and a denial counts as the negation of the form.

The finding itself comes from the tier T3 check `READ-COMMIT-CLASH`
(`Baroco/State/Dialectic.lean`), which reads what this module computes (`Commitments.clash?`).
-/

namespace Baroco.Validity

open Baroco.Oblig
open Baroco.Read
open Baroco.Logic (Form Runs)

/-- The author's commitments at the end of a reading, outside any supposition: each
proposition, with whether the author takes it to be so. They come in text order, each once. -/
def claimsOf (doc : Doc) (found : Asked) (reading : Reading) : List (String × Bool) :=
  let frame : State.Frame :=
    { reading, obligations := found.obligations, order := doc.blocks.map (·.id) }
  let last := ((State.trace frame).getLast?.map (·.2)).getD {}
  ((last.commits.filter fun commit =>
    commit.holder == .author && commit.ground != .supposed).map fun commit =>
      (commit.prop, commit.polarity)).eraseDups

/-- What tier T4 knows of the author's commitments in a reading. -/
structure Commitments where
  /-- The commitments to propositions with a form: each proposition, with whether the author
  takes it to be so. -/
  claims : List (String × Bool)
  /-- The forms of the commitments, each once; a denial is the negation of the form. -/
  forms : List Form
  /-- What the checks know of the consistency of the forms. -/
  consistency : Logic.Consistency
  /-- For forms with a modal operator that the checks read: the assumptions of the answer,
  namely the name and frame condition of every modality in the forms, in signature order. -/
  frames : List (String × Logic.Frame) := []
  deriving DecidableEq, Repr

namespace Commitments

/-- The proof file that the answer waits for, as its premises and conclusion: the file that
states that the forms are inconsistent. `sig` is the reading's signature; the file holds the
forms as the signature poses them. -/
def awaited (sig : Logic.Signature) (known : Commitments) : Option (List Form × Form) :=
  match known.consistency with
  | .unknown (.pending _) => some ((sig.pose known.forms .fls).1, .fls)
  | _ => none

/-- The commitments in the shape that the tier T3 check reads, if the logic refutes them. -/
def clash? (known : Commitments) : Option State.Clash :=
  let frames := known.frames.map fun (name, frame) => (name, frame.name)
  match known.consistency with
  | .inconsistent .table => some { claims := known.claims, how := "table", frames }
  | .inconsistent .script => some { claims := known.claims, how := "script", frames }
  | _ => none

end Commitments

/-- The author's commitments to propositions with a form, each paired with the form of the
commitment; a denial is the negation of the form. -/
def formalClaims (doc : Doc) (found : Asked) (reading : Reading) :
    List ((String × Bool) × Form) :=
  (claimsOf doc found reading).filterMap fun (prop, polarity) =>
    (formOf? reading prop).map fun form => ((prop, polarity), if polarity then form else .not form)

/-- The forms of the author's commitments, each once. -/
def commitmentForms (doc : Doc) (found : Asked) (reading : Reading) : List Form :=
  ((formalClaims doc found reading).map (·.2)).eraseDups

/-- What tier T4 knows of the author's commitments in a reading, given the runs of proof files
that the server holds: the result of the verdict procedure's consistency check on their
forms. Forms that have a modal operator and use letters only are read over Kripke models,
with the frame conditions of their modalities (`Logic.Signature.pose`). A modal form with a
term, an equality or a quantifier is not checked. -/
def commitmentsOf (runs : Runs) (limits : Logic.Search.Limits) (doc : Doc) (found : Asked)
    (reading : Reading) : Commitments :=
  let formal := formalClaims doc found reading
  let forms := (formal.map (·.2)).eraseDups
  { claims := formal.map (·.1)
    forms
    consistency := reading.forms.sig.consistencyOf runs limits forms
    frames := framesOf reading.forms.sig forms .fls }

end Baroco.Validity
