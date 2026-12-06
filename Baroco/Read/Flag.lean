import Baroco.Read.Reading
import Baroco.Report.Finding

/-!
# Independence flags

A finding that rests on readings is flagged by how independent its readers
were:

* `not-independent`: every reading it rests on is `shared`. The drafting
  session was reading its own text, so the finding says little about how
  the text reads to anyone else.
* `corroborated`: every reading it rests on is `fresh`, and another finding
  with the same check at the same words rests only on fresh readings by
  other readers. The two findings share no reader, so neither depends on
  the other.

A finding rests on the readings of those readers it names that have a
reading of the version. Findings from readings, from comparisons between
readings, and from style rules seen through a reader all carry these flags.
-/

namespace Baroco.Read

open Baroco.Report

/-- The flag of a finding that rests only on readings of the drafting session. -/
def notIndependent : String := "not-independent"

/-- The flag of a finding from fresh readers that a finding from other fresh readers repeats
at the same words. -/
def corroborated : String := "corroborated"

/-- Independence of each reader of a finding that has a reading of the version. -/
private def independences (readings : List Reading) (finding : Finding) : List Independence :=
  finding.readers.filterMap fun name =>
    (readings.find? (·.reader.id == name)).map (·.reader.independence)

/-- Whether a finding rests on at least one reading, and every reading it rests on has the
given independence. -/
private def restsOnly (independence : Independence) (readings : List Reading)
    (finding : Finding) : Bool :=
  let found := independences readings finding
  !found.isEmpty && found.all (· == independence)

/-- Appends to each finding the independence flag of its readers, if it has one. -/
def flagged (readings : List Reading) (findings : List Finding) : List Finding :=
  findings.map fun finding =>
    let isBacked := finding.place.isSome && restsOnly .fresh readings finding &&
      findings.any fun other =>
        other.check == finding.check && other.place == finding.place &&
        restsOnly .fresh readings other &&
        other.readers.all (!finding.readers.contains ·)
    { finding with
      flags := finding.flags ++
        (if restsOnly .shared readings finding then [notIndependent] else []) ++
        (if isBacked then [corroborated] else []) }

/-- Flags the findings of every reading of a version. Each list in `each` holds the findings
of one reading, and the result keeps the same lists. All the lists are flagged together, so
two fresh readers who report the same finding at the same words corroborate each other. -/
def flaggedEach (readings : List Reading) (each : List (List Finding)) : List (List Finding) :=
  (each.foldl (init := (([] : List (List Finding)), flagged readings each.flatten))
    fun (done, rest) own => (done ++ [rest.take own.length], rest.drop own.length)).1

end Baroco.Read
