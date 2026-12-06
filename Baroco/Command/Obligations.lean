import Baroco.Wire.Annotations
import Baroco.Wire.Lexicon
import Baroco.Wire.Oblig

/-!
# The `obligations` subcommand

`obligations` returns the obligations of a version of a document: the questions that a reader of
the text must answer. The lexicon's triggers and the sentences raise them. The request may carry
the version's syntax annotations in `syntax`. The head of every clause in the annotation in
force for a paragraph then raises a unit, and a narrow trigger raises an obligation where its
word has one of the trigger's parts of speech.

The request may name paragraphs and kinds, and the response then contains only the obligations
of those kinds in those paragraphs, in the request's paragraph order. The subcommand computes
the obligations of the whole document before it selects, because the first use of a technical
term is a fact about the document. An obligation therefore has the same id whether the response
covers some paragraphs or the whole document.

The response lists every obligation: a reader answers each one, so the list has no limit. It
also counts the silent places of each narrow trigger (where it raised nothing), and names the
reader whose annotation is in force for each paragraph.
-/

namespace Baroco.Command

open Lean (Json)

/-- The `obligations` subcommand. -/
def obligations : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    ("lexicon" :: "syntax" :: "paras" :: "kinds" :: Wire.documentFields)
  let document ← fields.document
  let layer := Wire.currentAnnotations document.blocks (← fields.annotations document)
  let blocks ← match fields.optional "paras" with
    | some cursor => cursor.paragraphs document
    | none => pure document.blocks
  let kinds ← fields.kinds
  let whole := Oblig.gen (Doc.of document.blocks (← fields.lexicon) (Wire.parsesOf layer))
  let raised := (whole.ofParas (blocks.map (·.id))).ofKinds kinds
  let found := raised.obligations
  let silent := raised.silentCounts
  let inForce := Wire.inForce blocks layer
  pure <| Json.mkObj [
    ("obligations", Json.arr (found.map Wire.obligationJson).toArray),
    ("silent", Wire.silentJson silent),
    ("in_force", Wire.inForceJson inForce),
    ("text", "\n".intercalate <|
      Wire.obligationsLine found :: found.map Wire.obligationLine ++
      (if silent.isEmpty then [] else [Wire.silentLine silent]) ++ Wire.inForceLines inForce)]

end Baroco.Command
