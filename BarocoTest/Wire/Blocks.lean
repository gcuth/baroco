import Baroco.Wire.Blocks

/-!
# Tests for `Baroco.Wire.Blocks`
-/

namespace BarocoTest.Wire.Blocks

open Lean (Json)
open Baroco.Source
open Baroco.Wire

deriving instance DecidableEq for Except

/-- A source with two paragraphs. -/
def source : List Char := "A b.\n\nC d.\n".toList

/-- The SHA-256 of `source`. -/
def sourceSha : String := "5cc9a170b629ebaee15fb180cc56b29e81792d26b9448c808bc31e8b733e2e5b"

/-- The JSON value in `text`, or `null` if `text` is not JSON. -/
def json (text : String) : Json := (Json.parse text).toOption.getD .null

/-- The record of layer L0 with the blocks `blocks` and the stamp `sha`, as JSON text. -/
def record (sha blocks : String) : String :=
  "{\"schema\": \"baroco/0.1\", \"sha\": \"" ++ sha ++ "\", \"blocks\": [" ++ blocks ++ "]}"

/-- One block of the kind `para`, as JSON text. -/
def para (id : String) (start stop : Nat) : String :=
  s!"\{\"kind\": \"para\", \"id\": \"{id}\", \"start\": {start}, \"end\": {stop}, \"spans\": []}"

/-- Decode the record in `text` for the source `source`, at the place `blocks`. The fault
of a rejected record is its message. -/
def decode (text : String) : Except String (List Block) :=
  (decodeBlocks source { path := "blocks", value := json text }).mapError (·.message)

/-- The code of the rejection of the record in `text`. -/
def code (text : String) : Option String :=
  match decodeBlocks source { path := "blocks", value := json text } with
  | .ok _ => none
  | .error rejection => some rejection.code

/-! ## Encoding -/

#guard (encodeBlocks source (segment source)).compress =
  "{\"blocks\":[" ++
  "{\"end\":4,\"id\":\"p01\",\"kind\":\"para\",\"spans\":[],\"start\":0}," ++
  "{\"end\":10,\"id\":\"p02\",\"kind\":\"para\",\"spans\":[],\"start\":6}]," ++
  "\"schema\":\"baroco/0.1\",\"sha\":\"" ++ sourceSha ++ "\"}"

#guard (encodeBlocks [] []).compress =
  "{\"blocks\":[],\"schema\":\"baroco/0.1\"," ++
  "\"sha\":\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\"}"

/-! ## Decoding -/

-- A record decodes to the blocks that it was made from.
#guard ["A b.\n\nC d.\n", "a\nb\n\nc", "é\n\nb", "", "\n\n  \na\n\n\n"].all fun text =>
  let chars := text.toList
  (decodeBlocks chars (Cursor.top (encodeBlocks chars (segment chars)))).toOption =
    some (segment chars)

-- The ids of a record are kept: after a revision they are not in text order.
#guard (decode (record sourceSha (para "p05" 0 4 ++ "," ++ para "p02" 6 10))).map
    (·.map fun block => (block.id.toString, String.ofList block.text)) =
  .ok [("p05", "A b."), ("p02", "C d.")]

/-! ## Records that do not fit the source -/

#guard decode (record "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" "") =
  .error ("The field \"blocks.sha\" is not the SHA-256 of the source: the record is for " ++
          "another source.")
#guard decode (record sourceSha (para "p01" 0 4)) =
  .error "The field \"blocks.blocks\" has 1 block, and the source has 2."
#guard decode (record sourceSha (para "p01" 0 4 ++ "," ++ para "p02" 6 9)) =
  .error ("The field \"blocks.blocks[1]\" is at the bytes 6 to 9, and block 1 of the source " ++
          "is at the bytes 6 to 10.")
#guard decode (record sourceSha (para "p01" 0 4 ++ "," ++ para "p01" 6 10)) =
  .error "The field \"blocks.blocks[1].id\" repeats the id \"p01\"."

-- A record that does not fit the source has the code `bad-blocks`, not `bad-request`.
#guard code (record sourceSha (para "p01" 0 4)) = some "bad-blocks"
#guard code (record sourceSha (para "p01" 0 4 ++ "," ++ para "p01" 6 10)) = some "bad-blocks"
#guard code (record "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" "") =
  some "bad-blocks"

/-! ## Records that do not have the form -/

#guard code "[]" = some "bad-request"
#guard code (record sourceSha (para "1" 0 4)) = some "bad-request"

#guard decode "[]" = .error "The field \"blocks\" must be an object."
#guard decode "{\"schema\": \"baroco/0.1\", \"blocks\": []}" =
  .error "The value at \"blocks\" has no field \"sha\"."
#guard decode ("{\"schema\": \"baroco/9.9\", \"sha\": \"" ++ sourceSha ++ "\", \"blocks\": []}") =
  .error "The field \"blocks.schema\" must be \"baroco/0.1\"."
#guard decode (record sourceSha
    "{\"kind\": \"table\", \"id\": \"p01\", \"start\": 0, \"end\": 4, \"spans\": []}") =
  .error "The field \"blocks.blocks[0].kind\" must be \"para\"."
#guard decode (record sourceSha (para "1" 0 4)) =
  .error ("The field \"blocks.blocks[0].id\" must be a paragraph id such as \"p01\".")
#guard decode (record sourceSha
    "{\"kind\": \"para\", \"id\": \"p01\", \"start\": 0, \"end\": 4, \"spans\": [1]}") =
  .error "The field \"blocks.blocks[0].spans\" must be an empty list."
#guard decode (record sourceSha "{\"kind\": \"para\", \"id\": \"p01\", \"start\": 0, \"spans\": []}") =
  .error "The value at \"blocks.blocks[0]\" has no field \"end\"."

end BarocoTest.Wire.Blocks
