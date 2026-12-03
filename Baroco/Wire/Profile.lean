import Baroco.State.Profile
import Baroco.Wire.Lexicon

/-!
# The JSON form of a profile

`schema/profile.json` describes the format. A profile document has the name
of the profile, its background terms in the field `background`, and the sorts
of ground that count as support for its reader in the field `accepts`:

```json
{"schema": "baroco/0.1", "name": "sceptic", "background": ["supervenience"],
 "accepts": ["background", "defined", "argued", "sourced"]}
```

A background term is the key of a form, as a word of a lexicon document is.
The MCP server reads a profile from the directory `profiles/` and gives it to
a subcommand in the field `profile` of a request.
-/

namespace Baroco.Wire

open Baroco.State

/-- The profile in the document at a cursor. -/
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

/-- The profile in the field `profile` of a request. -/
def Fields.profile (fields : Fields) : Decoded Profile := do
  (← fields.required "profile").profile

/-- The profile in the field `profile` of a request, if the request has this field. A
subcommand that takes a profile as an option runs no check of tier T3 without one. -/
def Fields.profile? (fields : Fields) : Decoded (Option Profile) :=
  match fields.optional "profile" with
  | some cursor => some <$> cursor.profile
  | none => pure none

end Baroco.Wire
