import Baroco.Report.Render
import Baroco.Wire.Lexicon

/-!
# The JSON form of a report

The JSON form has the same content as the Markdown form: every shown finding
by paragraph, the findings about the document, the checks, the waivers, the
lexicon overrides and the registers of the words.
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
    ("inactive_entries", report.run.doc.lexicon.taggedCount),
    ("waivers", Json.arr <| List.toArray <|
      (report.waivers.map fun (entry, reason) =>
        Json.mkObj [("by", "tool"), ("finding", findingId entry.id), ("reason", reason)]) ++
      report.sourceWaivers.map fun (waiver, hits) =>
        Json.mkObj [("by", "source"), ("rule", waiver.rule), ("para", waiver.target.toString),
                    ("reason", waiver.reason), ("hits", hits)]),
    ("drops", Json.arr <| List.toArray <| report.run.doc.lexicon.drops.map fun (name, member) =>
      Json.mkObj [("cls", name), ("member", memberJson member)]),
    ("registers", Json.arr <| List.toArray <| report.registers.map fun (word, register, reader) =>
      Json.mkObj <| [("word", (word : Json)), ("register", register.toString)] ++
        (reader.map fun name => ("reader", (name : Json))).toList)]

end Baroco.Wire
