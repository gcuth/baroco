import Baroco.Report.Render
import Baroco.Wire.Comparison
import Baroco.Wire.Intent
import Baroco.Wire.Lexicon
import Baroco.Wire.Proofs
import Baroco.Wire.Reading

/-!
# The JSON form of a report

The JSON form has the same content as the Markdown form: every shown finding
by paragraph, the findings about the document, the checks, the syntax
annotations with their states, the numbers of the obligations and of each
reading, the records of the readers, the profile and the blocked paragraphs
of tier T3, the waivers, the lexicon overrides, the registers of the words,
and the lists of the lexicon audit with the packs that are certified.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Report

/-- The JSON form of a report. -/
def encodeReport (report : Content) : Json :=
  let finding := encodeEntry report.blocks
  Json.mkObj [
    ("doc", report.doc),
    ("version", report.version),
    ("sha", report.sha),
    ("paras", report.blocks.length),
    ("words", report.words),
    ("counts", Json.mkObj [
      ("shown", report.shown.length),
      ("hidden", report.hidden),
      ("error", report.count .error),
      ("warn", report.count .warn),
      ("note", report.count .note),
      ("open", report.stillOpen)]),
    ("min_severity", report.floor.toString),
    ("paragraphs", Json.arr <| List.toArray <| report.blocks.filterMap fun block =>
      match report.inPara block.id with
      | [] => none
      | entries => some <| Json.mkObj [
          ("id", block.id.toString),
          ("findings", Json.arr (entries.map finding).toArray)]),
    ("document", Json.arr (report.aboutDocument.map finding).toArray),
    ("packs", report.run.packsJson),
    ("rules", report.run.rulesJson),
    ("in_force", report.run.inForceJson),
    ("syntax", Json.arr <| List.toArray <| report.annotations.map fun (reader, para, isCurrent) =>
      Json.mkObj [("reader", reader), ("para", para.toString),
                  ("state", if isCurrent then "current" else "stale")]),
    ("inactive_entries", report.run.inactiveEntries),
    ("waivers", Json.arr <| List.toArray <|
      (report.waivers.map fun (entry, reason) =>
        Json.mkObj [("by", "tool"), ("finding", findingId entry.id), ("reason", reason)]) ++
      report.sourceWaivers.map fun (waiver, hits) =>
        Json.mkObj [("by", "source"), ("rule", waiver.rule), ("para", waiver.target.toString),
                    ("reason", waiver.reason), ("hits", hits)]),
    ("drops", Json.arr <| List.toArray <| report.run.doc.lexicon.drops.map fun (name, member) =>
      Json.mkObj [("cls", name), ("member", memberJson member)]),
    ("added", Json.arr <| List.toArray <| report.run.doc.lexicon.added.map
      fun (name, member, reader) =>
        Json.mkObj [("cls", name), ("member", memberJson member), ("reader", reader)]),
    ("audit", Json.mkObj [("verbs", undecidedJson report.verbs),
                          ("nouns", undecidedJson report.nouns)]),
    ("certified", Json.arr (report.certified.map Json.str).toArray),
    ("obligations", Json.mkObj [("counts", kindCountsJson report.raised.obligations),
                                ("silent", silentJson report.raised.silentCounts)]),
    ("readers", Json.arr (report.readings.map fun (reading, _) =>
      readerJson reading.reader).toArray),
    ("readings", Json.arr <| List.toArray <| report.readings.map fun (reading, stale) =>
      let scope := reading.scope
      Json.mkObj
        [("reader", reading.reader.id),
         ("scope", Json.arr ((report.blocks.filter fun block => scope.contains block.id).map
            fun block => (block.id.toString : Json)).toArray),
         ("stale", Json.arr (stale.map fun para => (para.toString : Json)).toArray),
         ("obligations", tallyJson (report.tally reading))]),
    ("intent_sheet", sheetJson report.sheet),
    ("comparisons", Json.arr (report.comparisons.map fun comparison =>
      Json.mkObj (comparisonFields comparison)).toArray),
    ("coherence", match report.coherence with
      | none => Json.null
      | some (profile, known) => Json.mkObj
        [("profile", profile),
         ("readings", Json.arr (known.map fun one => Json.mkObj
            [("reader", one.reader),
             ("blocked", Json.arr (one.blocked.map fun (para, count) =>
                Json.mkObj [("para", para.toString), ("open", count)]).toArray)]).toArray)]),
    ("validity", Json.arr ((report.validity.filter (·.formal)).map fun one => Json.mkObj
      [("reader", one.reader),
       ("blocked", Json.arr (one.blocked.map fun (para, count) =>
          Json.mkObj [("para", para.toString), ("open", count)]).toArray),
       ("steps", Json.arr (one.steps.map fun result =>
          Json.mkObj (("id", (result.step.id : Json)) :: verdictFields result)).toArray),
       ("commitments", commitmentsJson one.commitments),
       ("restated", restatedJson one.drifts),
       ("awaited", one.awaited.eraseDups.length)]).toArray),
    ("registers", Json.arr <| List.toArray <| report.registers.map fun (word, register, reader) =>
      Json.mkObj <| [("word", (word : Json)), ("register", register.toString)] ++
        (reader.map fun name => ("reader", (name : Json))).toList)]

end Baroco.Wire
