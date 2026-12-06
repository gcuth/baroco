import Baroco.Logic.Proof
import Baroco.Validity.Commit
import Baroco.Report.Finding
import Baroco.Validity.Drift
import Baroco.Validity.Rendering
import Baroco.Wire.Reading
import Baroco.Wire.Sha256

/-!
# The wire format of the proofs: runs, proof files and verdicts

The executable starts no process. For a step that needs a proof, a response
of tier T4 has the proof file in its field `prove`: the id of the file, and
its text. The server runs Lean on the file and keeps the record of the run.
A request has the runs that the server has in its field `proofs`: for the id
of a proof file, the record of its run.

The id of a proof file is the SHA-256 of its text. The text states the step
with literals for its forms, so the id is the same for each step with the
same forms, in each version of each document.

A record of a run has three fields: `elaborated` (Lean accepted the file),
`axioms` (the axioms that Lean printed for the theorem) and `stopped` (the
run used its time).

The record of a step in a response of tier T4 has its verdict: `verdict`,
`certificate` or `stage`, `consistency`, `idle`, `alternatives`, `identified`
and `liberties` (`Baroco.Validity.StepResult`).
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Logic (Form Run Runs)
open Baroco.Read (Liberty)

/-- The id of a proof file: the SHA-256 of its text. -/
def proofId (source : String) : String := sha256 source

/-- The record of a run at a cursor. -/
private def run (cursor : Cursor) : Decoded Run := do
  let fields ← cursor.object ["elaborated", "axioms", "stopped"]
  let elaborated ← (← fields.required "elaborated").bool
  let axioms ← (← (← fields.required "axioms").array).mapM (·.string)
  let stopped ← (← fields.required "stopped").bool
  pure { elaborated, axioms, stopped }

/-- The runs of proof files that a request has in its field `proofs`: the id of a proof
file, and the record of its run. A request with no such field has no run. -/
def Fields.proofs (fields : Fields) : Decoded (List (String × Run)) :=
  match fields.optional "proofs" with
  | none => pure []
  | some cursor => do
    let entries ← cursor.anyObject
    entries.fields.toList.mapM fun (id, _) => do
      unless isSha256 id do
        throw <| badRequest <|
          s!"The field \"{cursor.path}\" has the name \"{id}\", which is not the id of a " ++
          "proof file: a SHA-256 of 64 hexadecimal digits in lower case."
      pure (id, ← run (← entries.required id))

/-- The runs as the verdict procedure reads them: the run of the proof file of a step is
the run with the id of this file. -/
def runsOf (known : List (String × Run)) : Runs := fun premises conclusion =>
  known.lookup (proofId (Logic.proofFile premises conclusion))

/-- The proof files that some steps wait for, as JSON: each file one time, with its id and
its text. A file is given by the premises and the conclusion that it states. -/
def proveJson (awaited : List (List Form × Form)) : Json :=
  let sources := (awaited.map fun (premises, conclusion) =>
    Logic.proofFile premises conclusion).eraseDups
  Json.arr (sources.map fun source =>
    Json.mkObj [("id", proofId source), ("source", source)]).toArray

/-- The field `frames` of an answer about modal forms: the frame condition of each modality
of the forms, for the name of the modality. An answer about forms with no modal operator has
no such field. -/
def framesFields (frames : List (String × Logic.Frame)) : List (String × Json) :=
  if frames.isEmpty then [] else
    [("frames", Json.mkObj (frames.map fun (name, frame) => (name, (frame.name : Json))))]

/-- What tier T4 knows of the commitments of the author, as JSON: the propositions with a
form that the author asserts (`props`) and denies (`denied`) outside a supposition, what the
checks know of the consistency of their forms (`consistent`, `inconsistent` or `unknown`),
the certificate of an inconsistency (`by`: `table` or `script`), and the stage at which the
procedure stopped with no answer (`stage`). Commitments with a modal form have the frame
conditions that the answer assumes (`frames`). -/
def commitmentsJson (known : Validity.Commitments) : Json :=
  let texts (items : List String) : Json :=
    Json.arr (items.map fun (item : String) => (item : Json)).toArray
  let (name, more) : String × List (String × Json) :=
    match known.consistency with
    | .consistent _ => ("consistent", [])
    | .inconsistent .table => ("inconsistent", [("by", "table")])
    | .inconsistent .script => ("inconsistent", [("by", "script")])
    | .unknown why =>
      ("unknown", ((Validity.stageOf? (.unknown why)).map fun stage =>
        ("stage", (stage : Json))).toList)
  Json.mkObj <|
    [("props", texts ((known.claims.filter (·.2)).map (·.1))),
     ("denied", texts ((known.claims.filter (!·.2)).map (·.1))),
     ("consistency", (name : Json))] ++ more ++ framesFields known.frames

/-- What tier T4 knows of the pairs of units that are held to say one thing, as JSON: for
each pair, the two units (`units`: the first unit, and the unit that says it again), what the
forms say of the second unit (`relation`: `same`, `stronger`, `weaker`, `unrelated` or
`unknown`), if the reading marks the second unit as a restatement (`marked`), and the other
readers who give the two units one proposition (`readers`). A pair with a modal form has the
frame conditions that the answer assumes (`frames`). -/
def restatedJson (drifts : List Validity.Drift) : Json :=
  let texts (items : List String) : Json :=
    Json.arr (items.map fun (item : String) => (item : Json)).toArray
  Json.arr (drifts.map fun drift => Json.mkObj <|
    [("units", texts [drift.first.id, drift.second.id]),
     ("relation", (drift.relation.name : Json)),
     ("marked", (drift.marked : Json)),
     ("readers", texts drift.readers)] ++ framesFields drift.frames).toArray

/-- The forms of a reading in words, as JSON: for each proposition with a form, the
proposition (`prop`), its form in controlled English (`say`), the units that express it
(`units`), each with its id, its paragraph, its words and their text, and the current reviews
of the form (`reviews`), each with its reader and its answer. -/
def renderingsJson (blocks : List Source.Block) (renderings : List Validity.Rendering)
    (reviews : List Validity.Reviewed) : Json :=
  Json.arr (renderings.map fun rendering => Json.mkObj
    [("prop", (rendering.prop : Json)),
     ("say", (rendering.say : Json)),
     ("reviews", Json.arr ((reviews.filter fun found =>
        found.current && found.review.prop == rendering.prop).map fun found =>
          Json.mkObj [("reader", (found.reviewer : Json)),
                      ("answer", (found.review.answer.name : Json))]).toArray),
     ("units", Json.arr (rendering.units.map fun unit => Json.mkObj
        [("id", (unit.id : Json)),
         ("para", (unit.place.para.toString : Json)),
         ("span", Json.arr #[unit.place.span.start, unit.place.span.stop]),
         ("quote", (((Report.quote blocks unit.place).getD "" : String) : Json))]).toArray)]).toArray

/-- The reviews that are for another form than the form of their proposition, as JSON: the
reader and the proposition of each one. -/
def staleReviewsJson (reviews : List Validity.Reviewed) : Json :=
  Json.arr ((reviews.filter (!·.current)).map fun found =>
    Json.mkObj [("reader", (found.reviewer : Json)), ("prop", (found.review.prop : Json))]).toArray

/-- The fields of the record of a step that say what tier T4 knows of it: its verdict, the
certificate of the verdict or the stage at which the procedure stopped, the consistency of
its premises, the liberties of its forms and, for a step that the truth table or a proof
shows, the premises that its conclusion does not need. A modal step has the frame condition
of each modality of its forms: an assumption of its verdict. A step with live alternatives of its
forms has the verdict of the step with each of them. A step that is not valid has, for each
pair of its symbols that the reading gives to one word in two places, the verdict of the step
with one symbol for the two. -/
def verdictFields (result : Validity.StepResult) : List (String × Json) :=
  let named (name : String) (value : Option String) : List (String × Json) :=
    (value.map fun text => (name, (text : Json))).toList
  let texts (items : List String) : Json :=
    Json.arr (items.map fun (item : String) => (item : Json)).toArray
  [("verdict", (result.verdictName : Json))] ++
  named "certificate" result.certificate? ++
  named "stage" result.stage? ++
  named "consistency" result.consistency? ++
  framesFields result.frames ++
  (match result.verdict? with
   | some (.valid _) => [("idle", texts result.idle)]
   | _ => []) ++
  (if result.alternatives.isEmpty then [] else
    [("alternatives", Json.arr (result.alternatives.map fun alt => Json.mkObj <|
       [("prop", (alt.prop : Json)), ("alt", (alt.number : Json)),
        ("verdict", (Validity.verdictName alt.result.verdict : Json))] ++
       named "certificate" (Validity.certificateOf? alt.result.verdict) ++
       named "stage" (Validity.stageOf? alt.result.verdict)).toArray)]) ++
  (if result.identified.isEmpty then [] else
    [("identified", Json.arr (result.identified.map fun pair => Json.mkObj <|
       [("symbols", texts [pair.first.sym, pair.second.sym]),
        ("lemma", (pair.first.lemma : Json)),
        ("verdict", (Validity.verdictName pair.result.verdict : Json))] ++
       named "certificate" (Validity.certificateOf? pair.result.verdict) ++
       named "stage" (Validity.stageOf? pair.result.verdict)).toArray)]) ++
  [("liberties", Json.arr (result.liberties.map libertyJson).toArray)]

end Baroco.Wire
