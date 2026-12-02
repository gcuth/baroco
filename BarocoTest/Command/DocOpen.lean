import Baroco.Command.DocOpen
import Baroco.Wire.Cli

/-!
# Tests for the subcommand `doc_open`

The golden tests in `fixtures/golden/doc_open` compare whole responses. These
tests look at single fields.
-/

namespace BarocoTest.Command.DocOpen

open Lean (Json)
open Baroco

/-- The response of `doc_open` to a request, as JSON. -/
def response (request : String) : Json :=
  (Json.parse (Wire.respond Command.docOpen request).stdout).toOption.getD .null

/-- A string field of a response. -/
def field (request name : String) : Option String :=
  ((response request).getObjValAs? String name).toOption

/-- The code of a rejection. -/
def code (request : String) : Option String :=
  ((response request).getObjVal? "error" >>= (·.getObjValAs? String "code")).toOption

-- The handle has the name of the title, the start of the SHA-256 of the text, and version 1.
#guard field "{\"schema\": \"baroco/0.1\", \"text\": \"abc\", \"title\": \"My Essay\"}" "doc" =
  some "my-essay-ba78@v001"
#guard field "{\"schema\": \"baroco/0.1\", \"text\": \"abc\"}" "doc" = some "doc-ba78@v001"

-- The response has the title only if the request has one.
#guard field "{\"schema\": \"baroco/0.1\", \"text\": \"abc\", \"title\": \"My Essay\"}" "title" =
  some "My Essay"
#guard field "{\"schema\": \"baroco/0.1\", \"text\": \"abc\"}" "title" = none
#guard field "{\"schema\": \"baroco/0.1\", \"text\": \"abc\", \"title\": null}" "title" = none

-- The summary counts paragraphs and words, in the singular for one.
#guard field "{\"schema\": \"baroco/0.1\", \"text\": \"One.\"}" "text" =
  some "Opened doc-7027@v001: 1 paragraph, 1 word.\np01: 1 word"

-- A text with no paragraph and a request with no text are rejected.
#guard code "{\"schema\": \"baroco/0.1\", \"text\": \"\"}" = some "empty-document"
#guard code "{\"schema\": \"baroco/0.1\", \"text\": \" \\n \"}" = some "empty-document"
#guard code "{\"schema\": \"baroco/0.1\"}" = some "bad-request"
#guard code "{\"schema\": \"baroco/0.1\", \"text\": \"abc\", \"path\": \"x\"}" = some "bad-request"

#guard Command.counted 0 "word" = "0 words"
#guard Command.counted 1 "word" = "1 word"
#guard Command.counted 2 "paragraph" = "2 paragraphs"

end BarocoTest.Command.DocOpen
