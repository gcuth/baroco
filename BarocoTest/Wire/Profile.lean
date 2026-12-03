import Baroco.Wire.Profile

/-!
# Tests for `Baroco.Wire.Profile`
-/

namespace BarocoTest.Wire.Profile

open Lean (Json)
open Baroco
open Baroco.State

deriving instance DecidableEq for Except

/-- The profile of a document with the JSON text `text`, or the message of the rejection. -/
def decode (text : String) : Except String Profile :=
  match Json.parse text with
  | .ok value => ((Wire.Cursor.top value).profile).mapError (·.message)
  | .error message => .error message

/-- A profile document with the fields `fields`, as JSON text. -/
def document (fields : String) : String := "{\"schema\": \"baroco/0.1\", " ++ fields ++ "}"

-- A profile has a name, its background terms, and the sorts of ground that it accepts.
#guard decode (document ("\"name\": \"sceptic\", \"background\": [\"supervenience\", \"qualia\"], " ++
    "\"accepts\": [\"background\", \"defined\", \"argued\", \"sourced\"]")) =
  .ok { name := "sceptic", background := ["supervenience", "qualia"]
        grounds := ["background", "defined", "argued", "sourced"] }
#guard (decode (document "\"name\": \"layperson\", \"background\": [], \"accepts\": [\"bare\"]")).map
    (fun profile => (profile.acceptsBare, profile.knows "qualia")) = .ok (true, false)
-- Each field is necessary, and the document has the schema id of this build.
#guard decode (document "\"name\": \"sceptic\", \"accepts\": []") =
  .error "The request has no field \"background\"."
#guard decode (document "\"name\": \"sceptic\", \"background\": []") =
  .error "The request has no field \"accepts\"."
#guard decode "{\"schema\": \"baroco/9.9\", \"name\": \"sceptic\", \"background\": [], \"accepts\": []}" =
  .error "The field \"schema\" must be \"baroco/0.1\"."
-- The name is in lower case, a background term is the key of a form, and a sort of ground is
-- of the closed list.
#guard decode (document "\"name\": \"The Sceptic\", \"background\": [], \"accepts\": []") =
  .error ("The field \"name\" must be the name of a profile: lower-case letters, digits and " ++
          "hyphens, with a letter first, such as \"sceptic\".")
#guard (decode (document "\"name\": \"sceptic\", \"background\": [\"Qualia\"], \"accepts\": []")).toOption
  = none
#guard decode (document "\"name\": \"sceptic\", \"background\": [], \"accepts\": [\"proved\"]") =
  .error ("The field \"accepts[0]\" must be \"background\", \"defined\", \"argued\", \"sourced\", " ++
          "\"exemplified\", \"bare\" or \"supposed\".")
#guard (decode (document ("\"name\": \"sceptic\", \"background\": [], \"accepts\": [], " ++
    "\"bare\": false"))).toOption = none
#guard (decode "[]").toOption = none

end BarocoTest.Wire.Profile
