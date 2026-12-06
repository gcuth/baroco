import Baroco.State.Profile
import Baroco.Wire.Lexicon

/-!
# Profile JSON

`schema/profile.json` describes the format. A profile document holds the profile's name, its
background terms in the field `background`, and in the field `accepts` the kinds of ground
that its reader accepts as support:

```json
{"schema": "baroco/0.1", "name": "sceptic", "background": ["supervenience"],
 "accepts": ["background", "defined", "argued", "sourced"]}
```

A background term is a form key, written like a word in a lexicon document. The MCP server
reads a profile from the directory `profiles/` and passes it to a subcommand in the request
field `profile`.
-/

namespace Baroco.Wire

open Baroco.State

/-- Decodes the profile document at a cursor. -/
def Cursor.profile (cursor : Cursor) : Decoded Profile := do
  let fields ← cursor.object ["schema", "name", "background", "accepts"]
  let schema ← fields.required "schema"
  unless (← schema.string) == schemaId do
    schema.mustBe s!"\"{schemaId}\""
  let nameCursor ← fields.required "name"
  let name ← nameCursor.string
  unless isName name do
    nameCursor.mustBe <|
      "the name of a profile: lower-case letters, digits and hyphens, with a letter first, " ++
      "such as \"sceptic\""
  let background ← (← (← fields.required "background").array).mapM fun item => do
    let term ← item.string
    unless isForm term do
      item.mustBe s!"a background term: {formRule}"
    pure term
  let grounds ← (← (← fields.required "accepts").array).mapM
    (closed (fun name => Ground.names.find? (· == name)) Ground.names)
  pure { name, background, grounds }

/-- The profile in the request field `profile`, which must be present. -/
def Fields.profile (fields : Fields) : Decoded Profile := do
  (← fields.required "profile").profile

/-- The profile in the request field `profile`, if present. A subcommand for which the
profile is optional runs no T3 checks without one. -/
def Fields.profile? (fields : Fields) : Decoded (Option Profile) :=
  match fields.optional "profile" with
  | some cursor => some <$> cursor.profile
  | none => pure none

end Baroco.Wire
