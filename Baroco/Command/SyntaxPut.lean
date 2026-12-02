import Baroco.Counted
import Baroco.Syntax.Wf
import Baroco.Wire.Conllu
import Baroco.Wire.Document
import Baroco.Wire.Log
import Baroco.Wire.Reader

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
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source

/-- The largest number of lines with a fault that a rejection names. -/
def lineFaultLimit : Nat := 10

/-- The rejection for the text at `path` of a request, which is not correct CoNLL-U text:
`faults` are its lines with a fault. -/
private def badConllu (path : String) (faults : List Wire.ConlluFault) : Wire.Rejection :=
  let rest := faults.length - lineFaultLimit
  ⟨"bad-conllu", "\n".intercalate <|
    [s!"The field \"{path}\" is not correct CoNLL-U text. Lines with a fault: {faults.length}."] ++
    ((faults.take lineFaultLimit).map fun fault => s!"Line {fault.line}: {fault.message}") ++
    (if rest == 0 then [] else [s!"... and {counted rest "more line"} with a fault."])⟩

/-- The fields and the lines of text for the findings of a rejected annotation. The findings
have no id, and the log gets no record. -/
private def rejectedFindings (blocks : List Block) (errors : List Report.Finding) :
    List (String × Json) × List String :=
  let rest := errors.length - Wire.findingLimit
  ([("findings", Json.arr ((errors.take Wire.findingLimit).map (Wire.encodeFinding blocks)).toArray),
    ("findings_total", errors.length),
    ("append", Json.arr #[])],
   (errors.take Wire.findingLimit).map (Wire.findingText blocks) ++
   (if rest == 0 then [] else [s!"... and {counted rest "more error"}."]))

/-- The subcommand `syntax_put`. -/
def syntaxPut : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    ("para" :: "reader" :: "conllu" :: "log" :: Wire.documentFields)
  let document ← fields.document
  let block ← (← fields.required "para").paragraph document
  if block.words.isEmpty then
    throw ⟨"no-words",
      s!"The paragraph \"{block.id}\" has no word, so it has no syntax annotation."⟩
  let reader ← (← fields.required "reader").reader
  let conllu ← fields.required "conllu"
  let annotation ← conllu.string
  let sentences ← match Wire.readConllu annotation with
    | .ok sentences => pure sentences
    | .error faults => throw (badConllu conllu.path faults)
  let log ← fields.log
  let result := Syntax.validate block reader sentences
  let rows := (sentences.map (·.rows.length)).sum
  let named := s!"the annotation of {block.id} by the reader {reader}"
  let common : List (String × Json) :=
    [("para", block.id.toString), ("reader", reader), ("accepted", result.rows.isSome),
     ("sentences", sentences.length), ("rows", rows)]
  let finish (more : List (String × Json)) (lines : List String) : Json :=
    Json.mkObj (("text", ("\n".intercalate lines : Json)) :: common ++ more)
  if result.rows.isNone then
    let (found, lines) := rejectedFindings document.blocks result.findings
    pure <| finish found <|
      (s!"Rejected {named}: {counted result.findings.length "error"}. Correct the rows and " ++
       "send the annotation again.") :: lines
  else
    let entries := log.record document.blocks result.findings
    let stillOpen := (entries.filter (·.status == .open)).length
    pure <| finish
      (("annotation", Json.mkObj [("reader", reader), ("para", block.id.toString),
          ("conllu", Wire.conlluFile annotation)]) ::
        Wire.findingsFields document.blocks entries entries)
      ([s!"Accepted {named}: {counted sentences.length "sentence"}, {counted rows "row"}.",
        s!"Syntax: {counted entries.length "finding"}" ++
          (if stillOpen == entries.length then "." else s!"; {stillOpen} open.")] ++
       Wire.findingsLines document.blocks entries)

end Baroco.Command
