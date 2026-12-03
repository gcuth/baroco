import Baroco.Source.Block
import Baroco.Wire.Envelope
import Baroco.Wire.Sha256

/-!
# The record of layer L1

The record lists the tokens and the words of one paragraph.
`schema/words.json` describes the format. The compact table is the form of the
same words for a reader: one line for each word.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Source

/-- One token of the record. -/
private def tokenJson (token : Token) : Json :=
  Json.mkObj [
    ("i", token.index), ("form", token.form), ("start", token.start), ("end", token.stop)]

/-- One word of the record. -/
private def wordJson (word : Word) : Json :=
  Json.mkObj [("w", word.index), ("tok", word.token), ("form", word.form)]

/-- The record of layer L1 for a block. The stamp is the SHA-256 of the text of the block. -/
def encodeWords (block : Block) : Json :=
  let tokens := block.tokens
  Json.mkObj [
    ("schema", schemaId),
    ("para", block.id.toString),
    ("sha", sha256Chars block.text),
    ("tokens", Json.arr (tokens.map tokenJson).toArray),
    ("words", Json.arr ((words tokens).map wordJson).toArray)]

/-- The lines of the compact table of some words: for each word, its number, a tab and its
form. -/
def wordLines (words : List Word) : List String :=
  words.map fun word => s!"{word.index}\t{word.form}"

/-- The compact table of some words: a line for each word. -/
def wordsTable (words : List Word) : String :=
  String.join ((wordLines words).map (· ++ "\n"))

end Baroco.Wire
