import Baroco.Wire.Annotations
import Baroco.Wire.Lexicon
import Baroco.Wire.Oblig

/-!
# The subcommand `obligations`

`obligations` gives the obligations of a version of a document: the questions
that a reader of the text answers. The triggers of the lexicon and the
sentences raise them. The request can hold the syntax annotations of the
version, in the field `syntax`: the head of each clause of the annotation in
force for a paragraph then raises a unit, and a narrow trigger raises an
obligation where its word has one of its parts of speech.

The request can name paragraphs and kinds. The response then has the
obligations of these kinds in these paragraphs, in the order of the
paragraphs of the request. The subcommand computes the obligations of the
document and then takes those of the request, because the first use of a
technical term is a fact about the document. So an obligation has the same id
in a response for some paragraphs and in a response for the whole document.

The response has each obligation: a reader answers each one, so the list has
no limit. It also has the number of places where each narrow trigger raised
nothing, and the reader of the annotation in force for each paragraph.
-/

namespace Baroco.Command

open Lean (Json)

/-- The subcommand `obligations`. -/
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
