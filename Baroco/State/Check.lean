import Baroco.Counted
import Baroco.Oblig.Discharge
import Baroco.Read.Flag
import Baroco.Read.Wf
import Baroco.State.Claims
import Baroco.State.Dialectic
import Baroco.State.Inferences
import Baroco.State.Labels
import Baroco.State.Pointers
import Baroco.State.Probe
import Baroco.State.Schemes
import Baroco.State.Status
import Baroco.State.Suppositions
import Baroco.State.Terms

/-!
# The checks of the coherence of a text: tier T3

Tier T3 reads the reading of one reader for a profile: it goes through the
units of the reading as a reader does, and its checks read the state of this
reader at each place (the specification, section 10.2). `coherenceOf` gives
what the tier knows of one reading, and `coherence` gives it for each reading
of a version.

* A reading that is not well-formed has no part in the tier: its findings
  are those of its form.
* An obligation with no answer blocks the tier for its paragraph (the
  specification, section 8.3): the tier gives no finding at the words of
  such a paragraph, because the reading does not say enough about them. The
  result names each blocked paragraph with the number of its open
  obligations. The states of the reader are those of the whole reading.
* A finding has the flag for the independence of its readers
  (`Baroco.Read.Flag`): two fresh readers whose readings give one finding at
  the same words corroborate each other.

The checks of the tier are the checks of the table of repairs
(`Baroco.State.Repairs`).

The result has the labels of the steps of the map too (`Baroco.State.Labels`):
they say which steps stand, and they are no findings.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report

/-- The ids of the checks of tier T3, in the order of the table of repairs. -/
def checks : List String := repairs.map (·.1)

/-- What tier T3 knows of the reading of one reader. -/
structure Coherence where
  /-- The reader. -/
  reader : String
  /-- The findings of the checks, without those at the words of a blocked paragraph. -/
  findings : List Finding
  /-- The paragraphs that the tier does not read, in the order of the text: each with the
  number of its obligations with no answer. -/
  blocked : List (ParaId × Nat)
  /-- The steps of the map of the reading, in their order: the id of a step, its label under
  the attacks of the map, and its label with the critical questions that the reader
  raises. -/
  steps : List (String × Arg.Label × Arg.Label)
  deriving DecidableEq, Repr

/-- The findings of the checks that give a fault of the text, for a walk. -/
def faultFindings (walk : Walk) : List Finding :=
  termFindings walk ++ pointerFindings walk ++ claimFindings walk ++ inferenceFindings walk ++
    suppositionFindings walk ++ dialecticFindings walk ++ schemeFindings walk ++
    supportFindings walk ++ thesisOutFindings walk

/-- The findings of each check of tier T3 for a walk: the faults, and the background terms
that the text needs. -/
def walkFindings (walk : Walk) : List Finding :=
  faultFindings walk ++ backgroundFindings faultFindings walk

/-- What tier T3 knows of a well-formed reading of a document, for a profile. `found` has
the obligations of the document, and `proved` has what the logic knows of the reading: the
labelling reads the verdicts of the steps, and the check of the commitments reads if the
logic refutes them. -/
def coherenceOf (doc : Doc) (found : Asked) (profile : Profile) (reading : Reading)
    (proved : Proved := {}) : Coherence :=
  let blocked := blockedParas doc found reading
  let frame : Frame :=
    { reading, obligations := found.obligations, order := doc.blocks.map (·.id) }
  let walk := { Walk.of doc frame profile found.bySyntax with
    verdicts := proved.verdicts, clash := proved.clash }
  { reader := reading.reader.id
    blocked
    steps := labelsOf walk
    findings := (walkFindings walk).filter fun finding =>
      !finding.place.any fun place => blocked.any (·.1 == place.para) }

/-- The findings of the checks of tier T3 for a well-formed reading and a profile, in the
order of the checks: each finding as its check, its severity and its place. A certificate
states this list (the specification, section 16). -/
def findings (doc : Doc) (found : Asked) (profile : Profile) (reading : Reading)
    (proved : Proved := {}) : List (String × Severity × Option Place) :=
  (coherenceOf doc found profile reading proved).findings.map fun finding =>
    (finding.check, finding.severity, finding.place)

/-- What tier T3 knows of a version of a document, for a profile: the result of each
well-formed reading, in the order of `readings`. Each finding has the flag for the
independence of its readers. `provedOf` gives what the logic knows of a reading. -/
def coherence (doc : Doc) (found : Asked) (profile : Profile) (readings : List Reading)
    (provedOf : Reading → Proved) : List Coherence :=
  let each := (wellFormed doc.blocks readings).map fun reading =>
    coherenceOf doc found profile reading (provedOf reading)
  (each.zip (flaggedEach readings (each.map (·.findings)))).map fun (one, findings) =>
    { one with findings }

/-- The findings of tier T3 of a version: those of each reading, in the order of the
readings. -/
def findingsOf (known : List Coherence) : List Finding := known.flatMap (·.findings)

/-- The blocked paragraphs of a version as text: for each reader with one, the paragraphs
with the numbers of their open obligations, as in `b1 for p02 (1 open obligation); b2 for
p01 (2 open obligations), p03 (1 open obligation)`. `known` has the blocked paragraphs of
each reader. -/
def blockedText (known : List (String × List (ParaId × Nat))) : String :=
  "; ".intercalate <| (known.filter (!·.2.isEmpty)).map fun (reader, blocked) =>
    let paras := blocked.map fun (para, count) =>
      s!"{para} ({counted count "open obligation"})"
    s!"{reader} for {", ".intercalate paras}"

end Baroco.State
