import Baroco.Counted
import Baroco.Syntax.Wf
import Baroco.Wire.Annotations
import Baroco.Wire.Lexicon
import Baroco.Wire.Log
import Baroco.Wire.Oblig

/-!
# The subcommand `syntax_put`

`syntax_put` takes the syntax annotation of one paragraph by one reader, as
CoNLL-U text, and validates it against the words of the paragraph.

A text that is not CoNLL-U text is a rejected request: the message names each
line with a fault. A paragraph with no word, such as a paragraph that is one
code span, has no annotation, so a request for it is rejected too. An annotation with an error of a check is a result with
`accepted: false`. Its findings say which rows to correct. They have no id,
because they are not findings about a layer of the document, and the
workspace does not store the annotation.

An annotation with no error is accepted. The response then has the text of
the annotation for the file of the workspace, in the field `annotation`. The
warnings and the notes of the validation are findings of the document: each
has its id and its state from the findings log of the request, and the field
`append` holds the records of the new findings.

The response for an accepted annotation also has the obligations that the
annotation adds to the paragraph: the units of its clauses, and the
obligations of the narrow triggers to which it gives a listed part of speech
(the specification, section 14). The annotation in force for a paragraph is
that of the first reader in the order of the names. So the request holds the
annotations that the workspace has, in the field `syntax`, and an annotation
that is not in force adds no obligation.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source

/-- The largest number of lines with a fault that a rejection names. -/
def lineFaultLimit : Nat := 10

/-- The rejection for the text at `path` of a request, which is not correct CoNLL-U text:
`faults` are its lines with a fault. -/
def badConllu (path : String) (faults : List Wire.ConlluFault) : Wire.Rejection :=
  let rest := faults.length - lineFaultLimit
  ⟨"bad-conllu", "\n".intercalate <|
    [s!"The field \"{path}\" is not correct CoNLL-U text. Lines with a fault: {faults.length}."] ++
    ((faults.take lineFaultLimit).map fun fault => s!"Line {fault.line}: {fault.message}") ++
    (if rest == 0 then [] else [s!"... and {counted rest "more line"} with a fault."])⟩

/-- The fields and the lines of text for the obligations that an accepted annotation adds.
`inForce` is the reader of the annotation in force for the block after the call. If this
is another reader, the annotation adds no obligation. -/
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

/-- The rejection for a paragraph with no word: it has no syntax annotation. -/
def noWords (block : Block) : Wire.Rejection :=
  ⟨"no-words", s!"The paragraph \"{block.id}\" has no word, so it has no syntax annotation."⟩

/-- The response for the annotation `annotation` of the block `block` by the reader
`reader`: the result of its validation and, for an accepted annotation, its text for the
workspace, its findings and the obligations that it adds. `fields` are the fields of the
request, with the findings log, the lexicon and the annotations of the workspace. `path` is
the place of the text in the request, for the rejection of a text that is not CoNLL-U
text. -/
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

/-- The subcommand `syntax_put`. -/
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
