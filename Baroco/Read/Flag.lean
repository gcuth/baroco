import Baroco.Read.Reading
import Baroco.Report.Finding

/-!
# The flags for the independence of the readers of a finding

A finding has a flag for the independence of the readers on whose readings
it rests (the specification, sections 9.1 and 9.5):

* `not-independent`: each of these readings has the independence `shared`.
  The drafting session reads its own text, so such a finding is no sign of
  what the text says to another reader.
* `corroborated`: each of these readings has the independence `fresh`, and
  another finding with the same check at the same words rests on fresh
  readings of other readers only. No reader of the one finding is a reader
  of the other, so the two findings do not depend on each other.

A finding rests on the readings of the readers that it names and that have a
reading of the version. The findings of the readings, of their comparisons,
and of the style rules in the view of a reader have these flags.
-/

namespace Baroco.Read

open Baroco.Report

/-- The flag of a finding that rests only on readings of the drafting session. -/
def notIndependent : String := "not-independent"

/-- The flag of a finding that fresh readers give at the same words, with no reader in
common. -/
def corroborated : String := "corroborated"

/-- The independence of each reader of a finding that has a reading of the version. -/
private def independences (readings : List Reading) (finding : Finding) : List Independence :=
  finding.readers.filterMap fun name =>
    (readings.find? (·.reader.id == name)).map (·.reader.independence)

/-- Does a finding rest on a reading at least, and only on readings with the independence
`independence`? -/
private def restsOnly (independence : Independence) (readings : List Reading)
    (finding : Finding) : Bool :=
  let found := independences readings finding
  !found.isEmpty && found.all (· == independence)

/-- The findings `findings` of a version with the readings `readings`, each with the flag for
the independence of its readers, after the flags that it has. -/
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

/-- The findings of each reading of a version, each with the flag for the independence of
its readers: `each` has the findings of one reading in each list, and the result has the
same lists. The findings of each list are read together, so two fresh readers whose readings
give one finding at the same words corroborate each other. -/
def flaggedEach (readings : List Reading) (each : List (List Finding)) : List (List Finding) :=
  (each.foldl (init := (([] : List (List Finding)), flagged readings each.flatten))
    fun (done, rest) own => (done ++ [rest.take own.length], rest.drop own.length)).1

end Baroco.Read
