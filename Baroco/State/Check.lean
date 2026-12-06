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
# Coherence checks (tier T3)

Tier T3 examines one reader's reading under a profile. It goes through the units of the
reading as a reader would, and its checks look at that reader's state at each place.
`coherenceOf` computes the result for one reading, and `coherence` computes it for every
well-formed reading of a version.

* A reading that is not well-formed takes no part in the tier; its only findings are those
  about its form.
* An unanswered obligation blocks the tier for its paragraph: the tier reports no finding at
  the words of that paragraph, because the reading does not say enough about them. The result
  lists every blocked paragraph with its number of open obligations. The reader's states
  still come from the whole reading.
* Every finding carries the independence flag of its readers (`Baroco.Read.Flag`): two fresh
  readers whose readings report the same finding at the same words corroborate each other.

The checks of the tier are those in the repair table (`Baroco.State.Repairs`).

The result also contains the labels of the steps of the map (`Baroco.State.Labels`). They say
which steps stand; they are not findings.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report

/-- Ids of the T3 checks, in the order of the repair table. -/
def checks : List String := repairs.map (·.1)

/-- Result of tier T3 for one reader's reading. -/
structure Coherence where
  /-- The reader. -/
  reader : String
  /-- Findings of the checks, except those at the words of a blocked paragraph. -/
  findings : List Finding
  /-- Paragraphs that the tier skips, in text order, each with its number of unanswered
  obligations. -/
  blocked : List (ParaId × Nat)
  /-- Steps of the reading's map, in map order: each step id with its label under the attacks
  of the map, and its label once the reader's critical questions are added. -/
  steps : List (String × Arg.Label × Arg.Label)
  deriving DecidableEq, Repr

/-- Findings of the checks that report faults in the text, for a walk. -/
def faultFindings (walk : Walk) : List Finding :=
  termFindings walk ++ pointerFindings walk ++ claimFindings walk ++ inferenceFindings walk ++
    suppositionFindings walk ++ dialecticFindings walk ++ schemeFindings walk ++
    supportFindings walk ++ thesisOutFindings walk

/-- Findings of every T3 check for a walk: the faults, then the background terms that the
text needs. -/
def walkFindings (walk : Walk) : List Finding :=
  faultFindings walk ++ backgroundFindings faultFindings walk

/-- Result of tier T3 for a well-formed reading of a document, under a profile. `found` holds
the obligations of the document, and `proved` holds what the logic has established about the
reading: the labelling uses the verdicts of the steps, and the commitment check uses whether
the logic refutes the commitments. -/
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

/-- Findings of the T3 checks for a well-formed reading under a profile, in check order, each
as its check id, severity and place. A certificate restates this list. -/
def findings (doc : Doc) (found : Asked) (profile : Profile) (reading : Reading)
    (proved : Proved := {}) : List (String × Severity × Option Place) :=
  (coherenceOf doc found profile reading proved).findings.map fun finding =>
    (finding.check, finding.severity, finding.place)

/-- Result of tier T3 for a version of a document under a profile: one result per well-formed
reading, in the order of `readings`. Every finding carries the independence flag of its
readers. `provedOf` returns what the logic has established about a reading. -/
def coherence (doc : Doc) (found : Asked) (profile : Profile) (readings : List Reading)
    (provedOf : Reading → Proved) : List Coherence :=
  let each := (wellFormed doc.blocks readings).map fun reading =>
    coherenceOf doc found profile reading (provedOf reading)
  (each.zip (flaggedEach readings (each.map (·.findings)))).map fun (one, findings) =>
    { one with findings }

/-- T3 findings of a version: those of every reading, in reading order. -/
def findingsOf (known : List Coherence) : List Finding := known.flatMap (·.findings)

/-- Renders the blocked paragraphs of a version: for each reader with at least one, the
paragraphs and their numbers of open obligations, as in `b1 for p02 (1 open obligation); b2
for p01 (2 open obligations), p03 (1 open obligation)`. `known` holds the blocked paragraphs
of each reader. -/
def blockedText (known : List (String × List (ParaId × Nat))) : String :=
  "; ".intercalate <| (known.filter (!·.2.isEmpty)).map fun (reader, blocked) =>
    let paras := blocked.map fun (para, count) =>
      s!"{para} ({counted count "open obligation"})"
    s!"{reader} for {", ".intercalate paras}"

end Baroco.State
