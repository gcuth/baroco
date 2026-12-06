import Baroco.Source.Block
import Baroco.Wire.Envelope
import Baroco.Wire.Sha256

/-!
# Layer L1 record

The L1 record lists the tokens and words of one paragraph. `schema/words.json` describes the
format. The compact table presents the same words for a reader, one line per word.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Source

/-- Encodes one token of the record. -/
private def tokenJson (token : Token) : Json :=
  Json.mkObj [
    ("i", token.index), ("form", token.form), ("start", token.start), ("end", token.stop)]

/-- Encodes one word of the record. -/
private def wordJson (word : Word) : Json :=
  Json.mkObj [("w", word.index), ("tok", word.token), ("form", word.form)]

/-- The L1 record for a block. The stamp is the SHA-256 of the block's text. -/
def encodeWords (block : Block) : Json :=
  let tokens := block.tokens
  Json.mkObj [
    ("schema", schemaId),
    ("para", block.id.toString),
    ("sha", sha256Chars block.text),
    ("tokens", Json.arr (tokens.map tokenJson).toArray),
    ("words", Json.arr ((words tokens).map wordJson).toArray)]

/-- The lines of the compact table: for each word, its number, a tab and its form. -/
def wordLines (words : List Word) : List String :=
  words.map fun word => s!"{word.index}\t{word.form}"

/-- The compact table of the words, one line per word. -/
def wordsTable (words : List Word) : String :=
  String.join ((wordLines words).map (· ++ "\n"))

end Baroco.Wire
