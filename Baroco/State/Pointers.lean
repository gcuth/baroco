import Baroco.State.Walk

/-!
# The checks of the references and of the pointers

A text points at its own parts: a pronoun refers to a thing that the text
named, a promise points at a later part, a back reference points at an
earlier part, and a question asks for an answer. A reading says where each
of them points. The checks give a finding where the reading found nothing
(the specification, section 10.2):

* `READ-REF-NONE`, an error: a reference to a chain with no mention before
  the word. A cataphoric reference needs a mention after the word.
* `READ-PROM-UNPAID`, a warning: a promise with no unit that delivers it. A
  promise that the text keeps in another place is no fault.
* `READ-BACK-MISSING`, an error: a back reference that points at nothing.
* `READ-QUEST-OPEN`, a warning: a real question with no unit that answers
  it.

The checks read the first answer of the reading to each obligation. A live
alternative of a reference is a finding of the comparisons (`DIFF-REF`), so
these checks do not read the alternatives.

A mention is before a word if it starts before the word in the order of the
text. The word of a reference is a mention of its own chain, and this mention
is not before the word.
-/

namespace Baroco.State

open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report

/-- The findings of `READ-REF-NONE`: an answer that a word refers to a chain, where the
chain has no mention before the word, or after it for a cataphoric reference. -/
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

/-- The findings of `READ-QUEST-OPEN`, `READ-PROM-UNPAID` and `READ-BACK-MISSING`: an answer
that names no unit and no words where the text needs them. -/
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

/-- The findings of the checks of the references and of the pointers. -/
def pointerFindings (walk : Walk) : List Finding :=
  referenceFindings walk ++ openFindings walk

end Baroco.State
