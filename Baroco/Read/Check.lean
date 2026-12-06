import Baroco.Oblig.Discharge
import Baroco.Read.Comparison
import Baroco.Read.Flag

/-!
# Checks of a stored reading (tier T2)

`readingFindings` computes the findings for one reader's reading of a
version. Reports and the document status use them.

* A reading that is not well-formed yields only its form findings
  (`READ-WF-*`), because the other checks assume a well-formed reading.
  `reading_put` stores only well-formed readings, so this happens only when
  someone has edited the file by hand.
* A well-formed reading yields findings for overlapping units and for
  sentences and clauses that no unit covers (`READ-COVER`), unanswered
  obligations (`OBL-OPEN`), inferences with no step in the map
  (`READ-INFER-NOSTEP`), antecedents that do not come before their words
  (`OBL-ANTE`), scope orders and senses that name nothing in their
  obligation (`OBL-ORDER`, `OBL-SENSE`), and answers to obligations that do
  not exist (`OBL-UNKNOWN`).

A reader may read only part of a document. Gaps and open obligations are
reported only in the paragraphs that the reading covers.

`uptake` collects everything tier T2 knows about a version: the findings of
every reading, the live alternatives of every well-formed reading, and the
findings of every comparison (the intent sheet against each reading, and each
pair of readings). Every finding carries the independence flag of its readers
(`Baroco.Read.Flag`).
-/

namespace Baroco.Read

open Baroco.Oblig
open Baroco.Report

/-- Reports `READ-INFER-NOSTEP` for each obligation that a reading with a map answers with an
inference but that no step of the map has as its marker. With the `READ-WF-RESOLVE` rule that
every step marker names an inference answer, this ties inferences and steps in both
directions. A reading with no map has no layer L5, so it gets no such finding.
`obligations` are the obligations of the document. -/
def stepFindings (reading : Reading) (obligations : List Obligation) : List Finding :=
  if reading.map.isEmpty then [] else
    obligations.filterMap fun obligation =>
      match (reading.answers.lookup obligation.key).bind (·.body) with
      | some (.inference ..) =>
        if !(reading.map.markedBy obligation.key).isEmpty then none else
          some {
            check := "READ-INFER-NOSTEP"
            severity := .error
            place := some ⟨obligation.para, obligation.span⟩
            message :=
              s!"The answer to {obligation.id} is an inference, and no step of the map has " ++
              "this obligation as its marker. Each inference of a reading with a map has a step."
            evidence := [("obligation", .text obligation.id)]
            repairs := ["Give a step with this marker in the field map.steps."]
            readers := [reading.reader.id] }
      | _ => none

/-- Findings for a reading of a document. `found` holds the obligations of the document. -/
def readingFindings (doc : Doc) (found : Asked) (reading : Reading) : List Finding :=
  match validate doc.blocks reading with
  | [] =>
    overlapFindings reading ++ gapFindings doc reading ++ openFindings doc reading found ++
      stepFindings reading found.obligations ++
      anteFindings doc reading found.obligations ++ orderFindings reading found.obligations ++
      senseFindings reading found.obligations ++ unknownFindings doc reading found.obligations
  | faults => faults

/-- Everything tier T2 knows about a version. -/
structure Uptake where
  /-- The findings of every reading, then the live alternatives of every well-formed reading,
  then the findings of every comparison. Each carries the independence flag of its
  readers. -/
  findings : List Finding
  /-- The comparisons of the version. -/
  comparisons : List Comparison

/-- Computes everything tier T2 knows about a version of a document. `found` holds the
obligations of the document, `sheet` is its intent sheet, and `readings` are its readings,
sorted by reader name. -/
def uptake (doc : Doc) (found : Asked) (sheet : Option Intent) (readings : List Reading) :
    Uptake :=
  let blocks := doc.blocks
  let comparisons := comparisonsOf blocks found.obligations sheet readings
  { findings := flagged readings <|
      readings.flatMap (readingFindings doc found) ++
      (wellFormed blocks readings).flatMap (liveFindings blocks found.obligations) ++
      comparisons.flatMap (·.findings)
    comparisons }

end Baroco.Read
