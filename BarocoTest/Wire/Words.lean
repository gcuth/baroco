import Baroco.Wire.Words

/-!
# Tests for `Baroco.Wire.Words`
-/

namespace BarocoTest.Wire.Words

open Baroco.Source
open Baroco.Wire

/-- The only block of a source with one paragraph. -/
def block (text : String) : Block :=
  (segment text.toList).headD { id := ⟨0⟩, start := 0, stop := 0, text := [] }

/-! ## The record of layer L1 -/

#guard (encodeWords (block "It doesn't follow.")).compress =
  "{\"para\":\"p01\",\"schema\":\"baroco/0.1\"," ++
  "\"sha\":\"d5ba7390ece12434c7a64c003a40704aba4a2dc524236cdfc0d5fbc9feaa08c4\"," ++
  "\"tokens\":[" ++
  "{\"end\":2,\"form\":\"It\",\"i\":0,\"start\":0}," ++
  "{\"end\":10,\"form\":\"doesn't\",\"i\":1,\"start\":3}," ++
  "{\"end\":17,\"form\":\"follow\",\"i\":2,\"start\":11}," ++
  "{\"end\":18,\"form\":\".\",\"i\":3,\"start\":17}]," ++
  "\"words\":[" ++
  "{\"form\":\"It\",\"tok\":0,\"w\":0}," ++
  "{\"form\":\"does\",\"tok\":1,\"w\":1}," ++
  "{\"form\":\"n't\",\"tok\":1,\"w\":2}," ++
  "{\"form\":\"follow\",\"tok\":2,\"w\":3}," ++
  "{\"form\":\".\",\"tok\":3,\"w\":4}]}"

-- The stamp is the SHA-256 of the text of the block, not of the source.
#guard ((segment "A b.\n\nC d.\n".toList).map fun block =>
    ((encodeWords block).getObjValAs? String "sha").toOption) =
  [some "013343fcb3eb9579ec8ca03e09b8c079e98c92cea0aa7d23f180f8f22b5cd111",
   some "eec4678957eaff2a30645ecccd49288bb772992116a36f081736560285bae856"]

/-! ## The compact table: one line for each word -/

#guard wordsTable ((block "It doesn't follow.").words) =
  "0\tIt\n1\tdoes\n2\tn't\n3\tfollow\n4\t.\n"
#guard wordsTable [] = ""
#guard wordLines ((block "It doesn't follow.").words) =
  ["0\tIt", "1\tdoes", "2\tn't", "3\tfollow", "4\t."]

/-! ## Word counts -/

-- Punctuation is a word in the table, and it does not count as a word of the text.
#guard wordCount ((block "It doesn't follow.").words) = 4
#guard wordCount ((block "Wait -- 3.14 (really)?").words) = 3
#guard wordCount [] = 0

end BarocoTest.Wire.Words
