import Baroco.Validity.Check

/-!
# What tier T4 knows of a reading, as text

A response of `check` with the tier T4 and a report say what the tier knows
of a reading in some lines of text (`Known.lines`): the verdict of each step
that the text presents as necessary, the consistency of the commitments of
the author, the pairs of units that are held to say one thing, and the
number of the proof files that the answers wait for.
-/

namespace Baroco.Validity

/-- The verdict of a step as a part of a line of text, with what the verdict rests on, and
with each live alternative that changes the verdict. The verdict of a modal step has the
frame conditions that it assumes: `know as S5`. -/
def verdictText (result : StepResult) : String :=
  let basis :=
    match result.certificate?, result.stage? with
    | some "table", _ => "truth table"
    | some "script", _ => "proof that Lean checked"
    | some "trivial", _ => "inconsistent premises"
    | some _, _ =>
      let things := (result.countermodel?.map fun (model : Logic.FinModel) => model.n + 1).getD 0
      s!"countermodel with {counted things (if result.isModal then "world" else "thing")}"
    | none, some "unformalised" => "no form"
    | none, some "unsupported" => "modal operator with no check"
    | none, some "pending" => "proof not run"
    | none, _ => "no proof"
  -- The live alternatives that change a verdict from invalid to valid, or from valid to
  -- invalid.
  let changes := result.alternatives.filterMap fun alt =>
    let other := verdictName alt.result.verdict
    if other != result.verdictName && other != "unknown" && result.verdictName != "unknown" &&
        certificateOf? alt.result.verdict != some "trivial" &&
        result.certificate? != some "trivial" then
      some s!"; {other} with the alternative {alt.number} of {alt.prop}"
    else none
  let frames := result.frames.map fun (name, frame) => s!"; {name} as {frame.name}"
  s!"{result.step.id} {result.verdictName} " ++
  s!"({basis}{"".intercalate frames}{"".intercalate changes})"

/-- The line of the commitments of the author: the number of the commitments with a form,
and what the checks know of the consistency of these forms. For forms with a modal operator,
the line has the frame conditions that the answer assumes: `know as S5`. -/
def commitmentsLine (known : Commitments) : String :=
  let frames := "".intercalate <| known.frames.map fun (name, frame) => s!"; {name} as {frame.name}"
  let basis :=
    match known.consistency with
    | .consistent model =>
      if known.frames.isEmpty then s!"consistent (model with {counted (model.n + 1) "thing"})"
      else s!"consistent (Kripke model with {counted (model.n + 1) "world"}{frames})"
    | .inconsistent .table => s!"inconsistent (truth table{frames})"
    | .inconsistent .script => s!"inconsistent (proof that Lean checked{frames})"
    | .unknown .modal => "consistency unknown (modal operator with no check)"
    | .unknown (.pending _) => s!"consistency unknown (proof not run{frames})"
    | .unknown (.unproved ..) => s!"consistency unknown (no proof{frames})"
  if known.claims.isEmpty then "Commitments of the author: none with a form."
  else s!"Commitments of the author: {known.claims.length} with a form; {basis}."

/-- What the forms say of a pair of units that are held to say one thing, as a part of a
line of text. -/
def driftText (drift : Drift) : String :=
  let (first, second) := (drift.first.id, drift.second.id)
  match drift.relation with
  | .same => s!"{second} says what {first} says"
  | .stronger => s!"{second} says more than {first}"
  | .weaker => s!"{second} says less than {first}"
  | .unrelated => s!"{second} and {first} say two things"
  | .unknown => s!"{second} and {first} have no answer"

/-- The lines of tier T4 about what it knows of a reading: the verdict of each step that the
text presents as necessary, the consistency of the commitments of the author, the pairs of
units that are held to say one thing, and the number of the proof files that the answers
wait for. A reading with no such pair has no line for them. -/
def Known.lines (known : Known) : List String :=
  let awaited := known.awaited.eraseDups.length
  [if known.steps.isEmpty then "Verdicts: no step of the map has the mode deductive."
   else s!"Verdicts: {", ".intercalate (known.steps.map verdictText)}.",
   commitmentsLine known.commitments] ++
  (if known.drifts.isEmpty then [] else
    [s!"Restatements: {"; ".intercalate (known.drifts.map driftText)}."]) ++
  (if awaited == 0 then [] else [s!"Proof files with no run: {awaited}."])

end Baroco.Validity
