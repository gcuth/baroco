import Baroco.Logic.Proof
import Baroco.Validity.Commit
import Baroco.Report.Finding
import Baroco.Validity.Drift
import Baroco.Validity.Rendering
import Baroco.Wire.Reading
import Baroco.Wire.Sha256

/-!
# Proof wire format: runs, proof files and verdicts

The executable starts no process. When a step needs a proof, a T4 response carries the proof
file in its field `prove`: the file's id and its text. The server runs Lean on the file and
keeps a record of the run. A later request passes the server's runs back in the field
`proofs`, mapping each proof-file id to the record of its run.

A proof file's id is the SHA-256 of its text. The text states the step with literals for its
forms, so every step with the same forms gets the same id, in every version of every
document.

A run record has three fields: `elaborated` (Lean accepted the file), `axioms` (the axioms
Lean printed for the theorem) and `stopped` (the run hit its time limit).

In a T4 response, the record of a step carries its verdict: `verdict`, `certificate` or
`stage`, `consistency`, `idle`, `alternatives`, `identified` and `liberties`
(`Baroco.Validity.StepResult`).
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Logic (Form Run Runs)
open Baroco.Read (Liberty)

/-- The id of a proof file: the SHA-256 of its text. -/
def proofId (source : String) : String := sha256 source

/-- Decodes the run record at a cursor. -/
private def run (cursor : Cursor) : Decoded Run := do
  let fields ← cursor.object ["elaborated", "axioms", "stopped"]
  let elaborated ← (← fields.required "elaborated").bool
  let axioms ← (← (← fields.required "axioms").array).mapM (·.string)
  let stopped ← (← fields.required "stopped").bool
  pure { elaborated, axioms, stopped }

/-- The runs in the request field `proofs`, each as a proof-file id with the record of its
run. Without the field, there are no runs. -/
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

/-- Presents the runs as the verdict procedure reads them: a step's run is the one recorded
under the id of its proof file. -/
def runsOf (known : List (String × Run)) : Runs := fun premises conclusion =>
  known.lookup (proofId (Logic.proofFile premises conclusion))

/-- The proof files that steps are waiting for, as JSON: each distinct file once, with its id
and text. Each file is given by the premises and conclusion it states. -/
def proveJson (awaited : List (List Form × Form)) : Json :=
  let sources := (awaited.map fun (premises, conclusion) =>
    Logic.proofFile premises conclusion).eraseDups
  Json.arr (sources.map fun source =>
    Json.mkObj [("id", proofId source), ("source", source)]).toArray

/-- The field `frames` of an answer about modal forms: the frame condition of each modality
in the forms, keyed by its name. An answer about forms with no modal operator has no such
field. -/
def framesFields (frames : List (String × Logic.Frame)) : List (String × Json) :=
  if frames.isEmpty then [] else
    [("frames", Json.mkObj (frames.map fun (name, frame) => (name, (frame.name : Json))))]

/-- What T4 knows about the author's commitments, as JSON: the propositions with a form that
the author asserts (`props`) or denies (`denied`) outside a supposition; what the checks know
about the consistency of their forms (`consistent`, `inconsistent` or `unknown`); for an
inconsistency, its certificate (`by`: `table` or `script`); and, when there is no answer, the
stage at which the procedure stopped (`stage`). Commitments with a modal form also list the
frame conditions that the answer assumes (`frames`). -/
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

/-- What T4 knows about pairs of units taken to say the same thing, as JSON. For each pair:
the two units (`units`: the first, then the one that restates it); what the forms say of the
second unit (`relation`: `same`, `stronger`, `weaker`, `unrelated` or `unknown`); whether the
reading marks the second unit as a restatement (`marked`); and the other readers who assign
both units one proposition (`readers`). A pair with a modal form also lists the frame
conditions that the answer assumes (`frames`). -/
def restatedJson (drifts : List Validity.Drift) : Json :=
  let texts (items : List String) : Json :=
    Json.arr (items.map fun (item : String) => (item : Json)).toArray
  Json.arr (drifts.map fun drift => Json.mkObj <|
    [("units", texts [drift.first.id, drift.second.id]),
     ("relation", (drift.relation.name : Json)),
     ("marked", (drift.marked : Json)),
     ("readers", texts drift.readers)] ++ framesFields drift.frames).toArray

/-- A reading's forms rendered in words, as JSON. For each proposition with a form: the
proposition (`prop`), its form in controlled English (`say`), the units that express it
(`units`, each with its id, paragraph, span and quoted text), and the current reviews of the
form (`reviews`, each with its reader and answer). -/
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

/-- The reviews made for a form other than their proposition's current form, as JSON: the
reader and proposition of each. -/
def staleReviewsJson (reviews : List Validity.Reviewed) : Json :=
  Json.arr ((reviews.filter (!·.current)).map fun found =>
    Json.mkObj [("reader", (found.reviewer : Json)), ("prop", (found.review.prop : Json))]).toArray

/-- The fields of a step record that report what T4 knows about the step: its verdict; the
verdict's certificate, or the stage at which the procedure stopped; the consistency of its
premises; the liberties of its forms; and, for a step shown valid by truth table or proof, the
premises its conclusion does not need. A modal step lists the frame condition of each
modality in its forms, which its verdict assumes. A step whose forms have live alternatives
gets the verdict under each alternative. A step that is not valid gets, for each pair of its
symbols that the reading assigns to the same word in two places, the verdict with one symbol
for both. -/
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
