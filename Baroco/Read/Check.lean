import Baroco.Oblig.Discharge
import Baroco.Read.Comparison
import Baroco.Read.Flag

/-!
# The checks of a stored reading: tier T2

`readingFindings` gives the findings of the reading of a version by one
reader. A report and the status of a document read them.

* A reading that is not well-formed has the findings of its form
  (`READ-WF-*`) and no other finding: the other checks read a well-formed
  reading. `reading_put` stores a well-formed reading only, so this is the
  case of a file that a person changed.
* A well-formed reading has the findings of the units that overlap and of the
  sentences and the clauses with no unit (`READ-COVER`), of the obligations
  with no answer (`OBL-OPEN`), of the antecedents that are not before their
  words (`OBL-ANTE`), and of the answers to no obligation (`OBL-UNKNOWN`).

A reader can read a part of a document. A gap and an open obligation are
findings in the paragraphs that the reading reads only.

`uptake` gives all that tier T2 knows of a version: the findings of each
reading, the live alternatives of each well-formed reading, and the findings
of each comparison of the version: the intent sheet with each reading, and
each two readings. Each of these findings has the flag for the independence of
its readers (`Baroco.Read.Flag`).
-/

namespace Baroco.Read

open Baroco.Oblig
open Baroco.Report

/-- The findings of a reading of a document. `found` has the obligations of the document. -/
def readingFindings (doc : Doc) (found : Asked) (reading : Reading) : List Finding :=
  match validate doc.blocks reading with
  | [] =>
    overlapFindings reading ++ gapFindings doc reading ++ openFindings doc reading found ++
      anteFindings doc reading found.obligations ++ orderFindings reading found.obligations ++
      senseFindings reading found.obligations ++ unknownFindings doc reading found.obligations
  | faults => faults

/-- What tier T2 knows of a version. -/
structure Uptake where
  /-- The findings: those of each reading, then the live alternatives of each well-formed
  reading, and then those of each comparison. Each has the flag for the independence of its
  readers. -/
  findings : List Finding
  /-- The comparisons of the version. -/
  comparisons : List Comparison

/-- What tier T2 knows of a version of a document: `found` has the obligations of the
document, `sheet` is its intent sheet, and `readings` are its readings in the order of the
names of the readers. -/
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
