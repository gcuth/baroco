import Baroco.Oblig.Discharge
import Baroco.Read.Wf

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
-/

namespace Baroco.Read

open Baroco.Oblig
open Baroco.Report

/-- The findings of a reading of a document. `found` has the obligations of the document. -/
def readingFindings (doc : Doc) (found : Asked) (reading : Reading) : List Finding :=
  match validate doc.blocks reading with
  | [] =>
    overlapFindings reading ++ gapFindings doc reading ++ openFindings doc reading found ++
      anteFindings doc reading found.obligations ++ unknownFindings doc reading found.obligations
  | faults => faults

end Baroco.Read
