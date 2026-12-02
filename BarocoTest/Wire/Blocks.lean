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
def record (sha blocks : String) (last : String := "p09") : String :=
  "{\"schema\": \"baroco/0.1\", \"sha\": \"" ++ sha ++ "\", \"last_id\": \"" ++ last ++
  "\", \"blocks\": [" ++ blocks ++ "]}"

/-- One block of the kind `para`, as JSON text. -/
def para (id : String) (start stop : Nat) : String :=
  s!"\{\"kind\": \"para\", \"id\": \"{id}\", \"start\": {start}, \"end\": {stop}, \"spans\": []}"

/-- Decode the record in `text` for the source `source`, at the place `blocks`. The result
is the blocks of text. The fault of a rejected record is its message. -/
def decode (text : String) : Except String (List Block) :=
  ((decodeBlocks source { path := "blocks", value := json text }).map fun (parts, _) =>
    textBlocks parts).mapError (·.message)

/-- The last id of the record in `text` for the source `source`, if the record is accepted. -/
def lastOf (text : String) : Option ParaId :=
  ((decodeBlocks source { path := "blocks", value := json text }).map (·.2)).toOption

/-- The code of the rejection of the record in `text`. -/
def code (text : String) : Option String :=
  match decodeBlocks source { path := "blocks", value := json text } with
  | .ok _ => none
  | .error rejection => some rejection.code

/-! ## Encoding -/

#guard (encodeBlocks source (layout source) ⟨2⟩).compress =
  "{\"blocks\":[" ++
  "{\"end\":4,\"id\":\"p01\",\"kind\":\"para\",\"spans\":[],\"start\":0}," ++
  "{\"end\":10,\"id\":\"p02\",\"kind\":\"para\",\"spans\":[],\"start\":6}]," ++
  "\"last_id\":\"p02\",\"schema\":\"baroco/0.1\",\"sha\":\"" ++ sourceSha ++ "\"}"

#guard (encodeBlocks [] [] ⟨7⟩).compress =
  "{\"blocks\":[],\"last_id\":\"p07\",\"schema\":\"baroco/0.1\"," ++
  "\"sha\":\"e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855\"}"


/-! ## Decoding -/

/-- A source with a block of each kind. -/
def mixed : List Char :=
  ("# Title ##\n\nText.\n- one\n> a\n> b\n\n[^1]: Note.\n```\ncode\n```\n<!-- c -->\n" ++
   "| a |\n\n---").toList

-- The last id of the blocks of a first version is the id of the last block of text.
#guard lastId (layout source) = ⟨2⟩ && lastId (layout mixed) = ⟨5⟩ && lastId [] = ⟨0⟩

-- Each kind of block has its fields: a block of text has an id and its markup, a heading has
-- a level, and a construct that the segmenter does not read has a name.
#guard ((encodeBlocks mixed (layout mixed) ⟨5⟩).getObjVal? "blocks" >>= (·.getArr?)).toOption.map
    (·.toList.map (·.compress)) = some [
  "{\"end\":10,\"id\":\"p01\",\"kind\":\"heading\",\"level\":1,\"spans\":[" ++
    "{\"end\":1,\"start\":0,\"type\":\"marker\"},{\"end\":10,\"start\":8,\"type\":\"marker\"}]," ++
    "\"start\":0}",
  "{\"end\":17,\"id\":\"p02\",\"kind\":\"para\",\"spans\":[],\"start\":12}",
  "{\"end\":23,\"id\":\"p03\",\"kind\":\"item\",\"spans\":[" ++
    "{\"end\":1,\"start\":0,\"type\":\"marker\"}],\"start\":18}",
  "{\"end\":31,\"id\":\"p04\",\"kind\":\"quote\",\"spans\":[" ++
    "{\"end\":1,\"start\":0,\"type\":\"marker\"},{\"end\":5,\"start\":4,\"type\":\"marker\"}]," ++
    "\"start\":24}",
  "{\"end\":44,\"id\":\"p05\",\"kind\":\"footnote\",\"spans\":[" ++
    "{\"end\":5,\"start\":0,\"type\":\"marker\"}],\"start\":33}",
  "{\"end\":57,\"kind\":\"code\",\"start\":45}",
  "{\"end\":68,\"kind\":\"comment\",\"start\":58}",
  "{\"end\":74,\"kind\":\"unsupported\",\"start\":69,\"what\":\"a table\"}",
  "{\"end\":79,\"kind\":\"unsupported\",\"start\":76," ++
    "\"what\":\"a thematic break or a setext heading\"}"]

/-- A paragraph with inline spans of each kind. -/
def inline : List Char :=
  "A *b* **c** `d` [e](u) [@k] f[^1] $x$ <!-- g --> h.".toList

-- An inline span has its kind, and a link has the offset of the end of its text.
#guard ((encodeBlocks inline (layout inline) ⟨1⟩).getObjVal? "blocks" >>= (·.getArrVal? 0) >>=
    (·.getObjVal? "spans") >>= (·.getArr?)).toOption.map (·.toList.map (·.compress)) = some [
  "{\"end\":5,\"start\":2,\"type\":\"emph\"}",
  "{\"end\":11,\"start\":6,\"type\":\"strong\"}",
  "{\"end\":15,\"start\":12,\"type\":\"code\"}",
  "{\"end\":22,\"start\":16,\"text_end\":18,\"type\":\"link\"}",
  "{\"end\":27,\"start\":23,\"type\":\"cite\"}",
  "{\"end\":33,\"start\":29,\"type\":\"note\"}",
  "{\"end\":37,\"start\":34,\"type\":\"math\"}",
  "{\"end\":48,\"start\":38,\"type\":\"comment\"}"]

-- A record decodes to the blocks that it was made from.
#guard ["A b.\n\nC d.\n", "a\nb\n\nc", "é\n\nb", "", "\n\n  \na\n\n\n", String.ofList mixed,
        String.ofList inline].all
  fun text =>
    let chars := text.toList
    (decodeBlocks chars (Cursor.top (encodeBlocks chars (layout chars) ⟨12⟩))).toOption =
      some (layout chars, ⟨12⟩)

-- The ids of a record are kept: after a revision they are not in text order.
#guard (decode (record sourceSha (para "p05" 0 4 ++ "," ++ para "p02" 6 10))).map
    (·.map fun block => (block.id.toString, String.ofList block.text)) =
  .ok [("p05", "A b."), ("p02", "C d.")]
-- The record gives the last id: the highest id that a version of the document used. It can
-- be higher than each id of the record, when a later paragraph was removed.
#guard lastOf (record sourceSha (para "p05" 0 4 ++ "," ++ para "p02" 6 10) "p07") = some ⟨7⟩
#guard (decode (record sourceSha (para "p05" 0 4 ++ "," ++ para "p02" 6 10) "p05")).isOk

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

-- A block of another kind, or with other markup, does not describe the block of the source.
#guard decode (record sourceSha ("{\"kind\": \"quote\", \"id\": \"p01\", \"start\": 0, \"end\": 4, " ++
    "\"spans\": []}," ++ para "p02" 6 10)) =
  .error ("The field \"blocks.blocks[0]\" does not describe block 0 of the source. The block is: " ++
          "{\"end\":4,\"id\":\"p01\",\"kind\":\"para\",\"spans\":[],\"start\":0}")
#guard code (record sourceSha ("{\"kind\": \"para\", \"id\": \"p01\", \"start\": 0, \"end\": 4, " ++
    "\"spans\": [{\"type\": \"marker\", \"start\": 0, \"end\": 1}]}," ++ para "p02" 6 10)) =
  some "bad-blocks"
#guard code (record sourceSha ("{\"kind\": \"code\", \"start\": 0, \"end\": 4}," ++ para "p02" 6 10)) =
  some "bad-blocks"

-- A record that does not fit the source has the code `bad-blocks`, not `bad-request`.
#guard code (record sourceSha (para "p01" 0 4)) = some "bad-blocks"
#guard code (record sourceSha (para "p01" 0 4 ++ "," ++ para "p01" 6 10)) = some "bad-blocks"
#guard code (record "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855" "") =
  some "bad-blocks"

-- The last id is not lower than an id of the record.
#guard decode (record sourceSha (para "p05" 0 4 ++ "," ++ para "p02" 6 10) "p04") =
  .error ("The field \"blocks.last_id\" is \"p04\", and the record has the paragraph " ++
          "\"p05\". The last id is the highest id that a version of the document used.")
#guard code (record sourceSha (para "p05" 0 4 ++ "," ++ para "p02" 6 10) "p04") = some "bad-blocks"

/-! ## Records that do not have the form -/

#guard code "[]" = some "bad-request"
#guard code (record sourceSha (para "1" 0 4)) = some "bad-request"

#guard decode "[]" = .error "The field \"blocks\" must be an object."
#guard decode "{\"schema\": \"baroco/0.1\", \"blocks\": []}" =
  .error "The value at \"blocks\" has no field \"sha\"."
#guard decode ("{\"schema\": \"baroco/0.1\", \"sha\": \"" ++ sourceSha ++ "\", \"blocks\": []}") =
  .error "The value at \"blocks\" has no field \"last_id\"."
#guard decode (record sourceSha (para "p01" 0 4 ++ "," ++ para "p02" 6 10) "2") =
  .error "The field \"blocks.last_id\" must be a paragraph id such as \"p01\"."
#guard decode ("{\"schema\": \"baroco/9.9\", \"sha\": \"" ++ sourceSha ++
    "\", \"last_id\": \"p02\", \"blocks\": []}") =
  .error "The field \"blocks.schema\" must be \"baroco/0.1\"."
#guard decode (record sourceSha
    "{\"kind\": \"table\", \"id\": \"p01\", \"start\": 0, \"end\": 4, \"spans\": []}") =
  .error ("The field \"blocks.blocks[0].kind\" must be \"para\", \"heading\", \"item\", " ++
          "\"quote\", \"footnote\", \"code\", \"comment\" or \"unsupported\".")
#guard decode (record sourceSha (para "1" 0 4)) =
  .error ("The field \"blocks.blocks[0].id\" must be a paragraph id such as \"p01\".")
#guard decode (record sourceSha
    "{\"kind\": \"para\", \"id\": \"p01\", \"start\": 0, \"end\": 4, \"spans\": [1]}") =
  .error "The field \"blocks.blocks[0].spans[0]\" must be an object."
#guard decode (record sourceSha ("{\"kind\": \"para\", \"id\": \"p01\", \"start\": 0, \"end\": 4, " ++
    "\"spans\": [{\"type\": \"bold\", \"start\": 0, \"end\": 1}]}")) =
  .error ("The field \"blocks.blocks[0].spans[0].type\" must be \"marker\", \"emph\", " ++
          "\"strong\", \"link\", \"code\", \"cite\", \"note\", \"math\" or \"comment\".")
-- Only a link has the offset of the end of its text.
#guard decode (record sourceSha ("{\"kind\": \"para\", \"id\": \"p01\", \"start\": 0, \"end\": 4, " ++
    "\"spans\": [{\"type\": \"link\", \"start\": 0, \"end\": 1}]}")) =
  .error "The value at \"blocks.blocks[0].spans[0]\" has no field \"text_end\"."
#guard decode (record sourceSha ("{\"kind\": \"para\", \"id\": \"p01\", \"start\": 0, \"end\": 4, " ++
    "\"spans\": [{\"type\": \"emph\", \"start\": 0, \"end\": 3, \"text_end\": 2}]}")) =
  .error ("The value at \"blocks.blocks[0].spans[0]\" has the unknown field \"text_end\". " ++
          "Its fields are: \"type\", \"start\", \"end\".")
-- The fields of a block are the fields of its kind.
#guard decode (record sourceSha
    "{\"kind\": \"code\", \"id\": \"p01\", \"start\": 0, \"end\": 4}") =
  .error ("The value at \"blocks.blocks[0]\" has the unknown field \"id\". Its fields are: " ++
          "\"kind\", \"start\", \"end\".")
#guard decode (record sourceSha
    "{\"kind\": \"heading\", \"id\": \"p01\", \"start\": 0, \"end\": 4, \"spans\": []}") =
  .error "The value at \"blocks.blocks[0]\" has no field \"level\"."
#guard decode (record sourceSha "{\"kind\": \"unsupported\", \"start\": 0, \"end\": 4}") =
  .error "The value at \"blocks.blocks[0]\" has no field \"what\"."
#guard decode (record sourceSha "{\"start\": 0, \"end\": 4}") =
  .error "The value at \"blocks.blocks[0]\" has no field \"kind\"."
#guard decode (record sourceSha "{\"kind\": \"para\", \"id\": \"p01\", \"start\": 0, \"spans\": []}") =
  .error "The value at \"blocks.blocks[0]\" has no field \"end\"."

end BarocoTest.Wire.Blocks
