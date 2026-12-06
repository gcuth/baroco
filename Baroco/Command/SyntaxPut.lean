import Baroco.Counted
import Baroco.Syntax.Wf
import Baroco.Wire.Annotations
import Baroco.Wire.Lexicon
import Baroco.Wire.Log
import Baroco.Wire.Oblig

/-!
# The `syntax_put` subcommand

`syntax_put` accepts one reader's syntax annotation of one paragraph, as CoNLL-U text, and
validates it against the paragraph's words.

Text that is not valid CoNLL-U is a rejected request, and the message names the faulty lines. A
paragraph without words, such as one that is a single code span, has no annotation, so a request
for it is rejected too. An annotation that fails a check returns `accepted: false`. Its findings
say which rows to correct. They have no id, because they are not findings about a layer of the
document, and the workspace does not store the annotation.

An annotation without errors is accepted. The response then carries the annotation text for the
workspace file in `annotation`. The warnings and notes from validation are document findings:
each takes its id and state from the request's findings log, and the `append` field contains
the records of the new findings.

The response for an accepted annotation also lists the obligations that the annotation adds to
the paragraph: the units of its clauses, and the obligations of the narrow triggers to which it
gives a listed part of speech. The annotation in force for a paragraph is that of the first
reader in name order. The request therefore carries the workspace's annotations in `syntax`, and
an annotation that is not in force adds no obligation.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source

/-- Maximum number of faulty lines that a rejection names. -/
def lineFaultLimit : Nat := 10

/-- Rejection for request text at `path` that is not valid CoNLL-U. `faults` are its faulty
lines. -/
def badConllu (path : String) (faults : List Wire.ConlluFault) : Wire.Rejection :=
  let rest := faults.length - lineFaultLimit
  ⟨"bad-conllu", "\n".intercalate <|
    [s!"The field \"{path}\" is not correct CoNLL-U text. Lines with a fault: {faults.length}."] ++
    ((faults.take lineFaultLimit).map fun fault => s!"Line {fault.line}: {fault.message}") ++
    (if rest == 0 then [] else [s!"... and {counted rest "more line"} with a fault."])⟩

/-- Response fields and text lines for the obligations that an accepted annotation adds.
`inForce` is the reader whose annotation is in force for the block after the call; if that is
another reader, the annotation adds no obligation. -/
private def addedObligations (block : Block) (reader inForce : String)
    (added : List Oblig.Obligation) : List (String × Json) × List String :=
  ([("in_force", Wire.inForceJson [(block.id, inForce)]),
    ("obligations", Json.arr (added.map Wire.obligationJson).toArray)],
   if inForce != reader then
     [s!"The annotation of the reader {inForce} is in force for {block.id}, so this " ++
      "annotation adds no obligation."]
   else if added.isEmpty then ["The annotation adds no obligation."]
   else
     s!"Obligations that the annotation adds: {added.length} ({Wire.kindCounts added})." ::
       added.map Wire.obligationLine)

/-- Rejection for a paragraph without words, which cannot have a syntax annotation. -/
def noWords (block : Block) : Wire.Rejection :=
  ⟨"no-words", s!"The paragraph \"{block.id}\" has no word, so it has no syntax annotation."⟩

/-- Response for `reader`'s `annotation` of `block`: the validation result and, for an accepted
annotation, its text for the workspace, its findings and the obligations it adds. `fields` are
the request fields, including the findings log, the lexicon and the workspace's annotations.
`path` locates the annotation text in the request, for rejecting text that is not valid
CoNLL-U. -/
def annotationResponse (fields : Wire.Fields) (document : Wire.Document) (block : Block)
    (reader path annotation : String) : Wire.Decoded Json := do
  let sentences ← match Wire.readConllu annotation with
    | .ok sentences => pure sentences
    | .error faults => throw (badConllu path faults)
  let log ← fields.log
  let lexicon ← fields.lexicon
  let stored ← fields.annotations document
  let result := Syntax.validate block reader sentences
  let rows := (sentences.map (·.rows.length)).sum
  let named := s!"the annotation of {block.id} by the reader {reader}"
  let common : List (String × Json) :=
    [("para", block.id.toString), ("reader", reader), ("accepted", result.rows.isSome),
     ("sentences", sentences.length), ("rows", rows)]
  let finish (more : List (String × Json)) (lines : List String) : Json :=
    Json.mkObj (("text", ("\n".intercalate lines : Json)) :: common ++ more)
  match result.rows with
  | none =>
    let (found, lines) := Wire.rejectedFindings document.blocks result.findings
    pure <| finish (found ++ [Wire.noAppend]) <|
      (s!"Rejected {named}: {counted result.findings.length "error"}. Correct the rows and " ++
       "send the annotation again.") :: lines
  | some typed =>
    let entries := log.record document.blocks result.findings
    let stillOpen := (entries.filter (·.status == .open)).length
    let earlier := (Wire.currentAnnotations [block] stored).find? fun current =>
      current.reader < reader
    let inForce := (earlier.map (·.reader)).getD reader
    let added := if inForce == reader then
        let others := (Wire.parsesOf (Wire.currentAnnotations document.blocks stored)).filter
          (·.1 != block.id)
        Oblig.addedBySyntax
          (Doc.of document.blocks lexicon ((block.id, { reader, rows := typed }) :: others))
          block.id
      else []
    let (obligations, obligationLines) := addedObligations block reader inForce added
    pure <| finish
      (("annotation",
          Wire.Annotation.toJson { reader, para := block.id, text := Wire.conlluFile annotation }) ::
        Wire.findingsFields document.blocks entries entries ++ obligations)
      ([s!"Accepted {named}: {counted sentences.length "sentence"}, {counted rows "row"}.",
        s!"Syntax: {counted entries.length "finding"}" ++
          (if stillOpen == entries.length then "." else s!"; {stillOpen} open.")] ++
       Wire.findingsLines document.blocks entries ++ obligationLines)

/-- The `syntax_put` subcommand. -/
def syntaxPut : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    ("para" :: "reader" :: "conllu" :: "log" :: "lexicon" :: "syntax" :: Wire.documentFields)
  let document ← fields.document
  let block ← (← fields.required "para").paragraph document
  if block.words.isEmpty then
    throw (noWords block)
  let reader ← (← fields.required "reader").reader
  let conllu ← fields.required "conllu"
  annotationResponse fields document block reader conllu.path (← conllu.string)

end Baroco.Command
