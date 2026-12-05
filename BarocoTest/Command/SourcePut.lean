import Baroco.Command.SourcePut
import Baroco.Wire.Cli

/-!
# Tests for the subcommand `source_put`
-/

namespace BarocoTest.Command.SourcePut

open Baroco
open Lean (Json)

/-- The response of `source_put` for the fields `fields` of a request. -/
def response (fields : String) : Option Json :=
  (Json.parse (Wire.respond Command.sourcePut
    ("{\"schema\": \"baroco/0.1\", " ++ fields ++ "}")).stdout).toOption

/-- The text of a field of the response. -/
def field (fields name : String) : Option String :=
  (response fields).bind fun found => (found.getObjValAs? String name).toOption

/-- The code and the message of the rejection of a request. -/
def rejection (fields : String) : Option (String × String) := do
  let error ← ((← response fields).getObjVal? "error").toOption
  pure ((← (error.getObjValAs? String "code").toOption),
        (← (error.getObjValAs? String "message").toOption))

-- The response has the key of the source, the number of the words of its text with a
-- letter or a digit, and the SHA-256 of the text.
#guard field "\"key\": \"smith2020\", \"text\": \"The result is robust.\\n\\nIt is new.\"" "text" =
  some "Registered the text of the source smith2020: 7 words."
#guard ((response "\"key\": \"lee:2019.a\", \"text\": \"One.\"").bind fun found =>
    (found.getObjValAs? Nat "words").toOption) = some 1
#guard field "\"key\": \"lee:2019.a\", \"text\": \"One.\"" "key" = some "lee:2019.a"
#guard field "\"key\": \"a1\", \"text\": \"abc\"" "sha" =
  some "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"

-- A key is a citation key, and the two fields must be present.
#guard rejection "\"key\": \"Smith (2020)\", \"text\": \"One.\"" =
  some ("bad-request",
        "The field \"key\" must be the citation key of a source, such as \"smith2020\".")
#guard rejection "\"key\": \"smith2020\"" =
  some ("bad-request", "The request has no field \"text\".")
#guard rejection "\"text\": \"One.\"" = some ("bad-request", "The request has no field \"key\".")
#guard (rejection "\"key\": \"a1\", \"text\": 7").map (·.1) = some "bad-request"

-- A text with no word is rejected.
#guard rejection "\"key\": \"smith2020\", \"text\": \"\"" =
  some ("empty-source",
        "The text of the source has no word. Give the text of the source in the field \"text\".")
#guard (rejection "\"key\": \"smith2020\", \"text\": \"... !\"").map (·.1) = some "empty-source"

end BarocoTest.Command.SourcePut
