import Baroco.State.Walk

/-!
# Reference and pointer checks

A text points at its own parts: a pronoun refers to something the text has named, a promise
points at a later part, a back reference points at an earlier part, and a question asks for
an answer. A reading says where each of them points. These checks report the places where
the reading found nothing:

* `READ-REF-NONE`, an error: a reference to a chain that has no mention before the word. A
  cataphoric reference needs a mention after the word instead.
* `READ-PROM-UNPAID`, a warning: a promise that no unit delivers. A promise delivered outside
  the paragraphs of the document is not a fault.
* `READ-BACK-MISSING`, an error: a back reference that points at nothing.
* `READ-QUEST-OPEN`, a warning: a real question that no unit answers.

The checks look only at the reading's first answer to each obligation. A live alternative for
a reference is reported by the comparisons (`DIFF-REF`), so these checks ignore alternatives.

A mention is before a word if it starts before the word in text order. The word of a
reference is itself a mention of its chain, and that mention is not before the word.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report

/-- Findings of `READ-REF-NONE`: an answer that a word refers to a chain that has no mention
before the word (or after it, for a cataphoric reference). -/
def referenceFindings (walk : Walk) : List Finding :=
  walk.frame.obligations.filterMap fun obligation =>
    match walk.frame.answer obligation with
    | some (.reference (.chain id) cataphoric) =>
      let place : Place := ⟨obligation.para, obligation.span⟩
      let chain := walk.frame.reading.chains.find? (·.id == id)
      let isNamed := ((chain.map (·.mentions)).getD []).any fun mention =>
        if cataphoric then place.startsBefore walk.frame.order mention
        else mention.startsBefore walk.frame.order place
      if isNamed then none else
        some <| walk.fault "READ-REF-NONE" .error (some place)
          (s!"The answer to {obligation.id} says that this word refers to the chain {id}" ++
           ((chain.map fun found => s!" \"{found.label}\"").getD "") ++
           s!", and the chain has no mention {if cataphoric then "after" else "before"} the word.")
          [("obligation", .text obligation.id), ("chain", .text id)]
          (walk.annotators [obligation])
    | _ => none

/-- Findings of `READ-QUEST-OPEN`, `READ-PROM-UNPAID` and `READ-BACK-MISSING`: an answer that
names neither a unit nor words where the text needs one. -/
def openFindings (walk : Walk) : List Finding :=
  walk.frame.obligations.filterMap fun obligation =>
    let place : Place := ⟨obligation.para, obligation.span⟩
    let fault (check : String) (severity : Severity) (message : String) : Option Finding :=
      some <| walk.fault check severity (some place) message
        [("obligation", .text obligation.id)] (walk.annotators [obligation])
    match walk.frame.answer obligation with
    | some (.question none) =>
      fault "READ-QUEST-OPEN" .warn "The text asks a question here, and no unit answers it."
    | some (.promise gloss .missing) =>
      fault "READ-PROM-UNPAID" .warn <|
        "No unit delivers what the text promises here" ++
        (if gloss.isEmpty then "." else s!": {gloss}.")
    | some (.pointer none) =>
      fault "READ-BACK-MISSING" .error
        "The words point back, and the reader found nothing before them that they point at."
    | _ => none

/-- Findings of all reference and pointer checks. -/
def pointerFindings (walk : Walk) : List Finding :=
  referenceFindings walk ++ openFindings walk

end Baroco.State
