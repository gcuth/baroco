import Baroco.State.Walk
import Baroco.Validity.Steps

/-!
# The consistency of the commitments of the author

The author of a text is committed to each proposition that the text asserts
or denies outside a supposition. A text that commits its author to
propositions of which no situation makes each one true has a fault, and the
forms of the propositions show it (the specification, section 11.7):
`commitmentsOf` runs step 2 of the verdict procedure on these forms
(`Baroco.Logic.consistencyOf`). A model shows that the commitments are
consistent. The truth table, or a proof that Lean checked, shows that they
entail the form that is never true.

Forms with a modal operator and with letters only are read for Kripke models
(the specification, section 11.9): the procedure reads them as the signature
of the reading poses them (`Baroco.Logic.Signature.pose`), and the answer
has the frame conditions of their modalities as its assumptions.

The commitments are those of the state of a reader at the end of the text
(`Baroco.State.trace`): the state is the same for each profile. Only a
commitment to a proposition with a form is read, and a denial is the denial
of the form.

The finding is that of the check `READ-COMMIT-CLASH` of tier T3
(`Baroco/State/Dialectic.lean`), which reads what this module knows
(`Commitments.clash?`).
-/

namespace Baroco.Validity

open Baroco.Oblig
open Baroco.Read
open Baroco.Logic (Form Runs)

/-- The commitments of the author at the end of a reading, outside each supposition: the
proposition, and if the author takes it to be so. They are in the order of the text, each
one time. -/
def claimsOf (doc : Doc) (found : Asked) (reading : Reading) : List (String × Bool) :=
  let frame : State.Frame :=
    { reading, obligations := found.obligations, order := doc.blocks.map (·.id) }
  let last := ((State.trace frame).getLast?.map (·.2)).getD {}
  ((last.commits.filter fun commit =>
    commit.holder == .author && commit.ground != .supposed).map fun commit =>
      (commit.prop, commit.polarity)).eraseDups

/-- What tier T4 knows of the commitments of the author of a reading. -/
structure Commitments where
  /-- The commitments to a proposition with a form: the proposition, and if the author takes
  it to be so. -/
  claims : List (String × Bool)
  /-- The forms of the commitments, each one time: a denial is the denial of the form. -/
  forms : List Form
  /-- What the checks know of the consistency of the forms. -/
  consistency : Logic.Consistency
  /-- For forms with a modal operator that the checks read: the assumptions of the answer.
  They are the name and the frame condition of each modality of the forms, in the order of
  the signature. -/
  frames : List (String × Logic.Frame) := []
  deriving DecidableEq, Repr

namespace Commitments

/-- The proof file that the answer waits for, as its premises and its conclusion: the file
that says that the forms are inconsistent. `sig` is the signature of the reading: the file
has the forms as the signature poses them. -/
def awaited (sig : Logic.Signature) (known : Commitments) : Option (List Form × Form) :=
  match known.consistency with
  | .unknown (.pending _) => some ((sig.pose known.forms .fls).1, .fls)
  | _ => none

/-- The commitments for the check of tier T3, if the logic refutes them. -/
def clash? (known : Commitments) : Option State.Clash :=
  let frames := known.frames.map fun (name, frame) => (name, frame.name)
  match known.consistency with
  | .inconsistent .table => some { claims := known.claims, how := "table", frames }
  | .inconsistent .script => some { claims := known.claims, how := "script", frames }
  | _ => none

end Commitments

/-- The commitments of the author to a proposition with a form, each with the form of the
commitment: a denial is the denial of the form. -/
def formalClaims (doc : Doc) (found : Asked) (reading : Reading) :
    List ((String × Bool) × Form) :=
  (claimsOf doc found reading).filterMap fun (prop, polarity) =>
    (formOf? reading prop).map fun form => ((prop, polarity), if polarity then form else .not form)

/-- The forms of the commitments of the author, each one time. -/
def commitmentForms (doc : Doc) (found : Asked) (reading : Reading) : List Form :=
  ((formalClaims doc found reading).map (·.2)).eraseDups

/-- What tier T4 knows of the commitments of the author of a reading of a document, with the
runs of proof files that the server has: step 2 of the verdict procedure for their forms.
Forms with a modal operator and with letters only are read for Kripke models, with the frame
conditions of their modalities (`Logic.Signature.pose`). A modal form with a term, an
equality or a quantifier has no check in this build. -/
def commitmentsOf (runs : Runs) (limits : Logic.Search.Limits) (doc : Doc) (found : Asked)
    (reading : Reading) : Commitments :=
  let formal := formalClaims doc found reading
  let forms := (formal.map (·.2)).eraseDups
  { claims := formal.map (·.1)
    forms
    consistency := reading.forms.sig.consistencyOf runs limits forms
    frames := framesOf reading.forms.sig forms .fls }

end Baroco.Validity
