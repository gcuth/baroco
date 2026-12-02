import Baroco.Lexicon.Lex
import Baroco.Wire.Decode

/-!
# Lexicon documents in a request

A request carries the lexicon in the field `lexicon`, as three documents:
`base` (required), `house` and `local` (optional). `schema/lexicon.json`
describes one document. The MCP server reads the documents from
`lexicon/base.json`, `lexicon/house.json` and the local lexicon of the
workspace, and does not read their content.
-/

namespace Baroco.Wire

/-- Is `name` a class name: lower-case words with hyphens between them? -/
private def isClassName (name : String) : Bool :=
  !name.isEmpty && (name.splitOn "-").all fun word => !word.isEmpty && word.all Char.isLower

/-- Is `text` a form: in lower case, with no whitespace and no `/`? -/
private def isForm (text : String) : Bool :=
  !text.isEmpty && text == text.toLower && text.all fun c => !c.isWhitespace && c != '/'

/-- The form at a cursor. -/
private def form (cursor : Cursor) : Decoded String := do
  let text ← cursor.string
  if isForm text then pure text
  else cursor.mustBe "a form in lower case with no space and no \"/\""

/-- The classes in the object at a cursor. -/
private def classes (cursor : Cursor) : Decoded (List (String × List String)) :=
  match cursor.value with
  | .obj fields => fields.toList.mapM fun (name, value) => do
      unless isClassName name do
        throw <| badRequest <|
          s!"The field \"{cursor.path}\" has the class name \"{name}\". A class name must be " ++
          "lower-case words with hyphens between them, such as \"grand-noun\"."
      let members ← Cursor.array { path := s!"{cursor.path}.{name}", value }
      pure (name, ← members.mapM form)
  | _ => cursor.mustBe "an object"

/-- The lexicon in the document at a cursor. -/
def Cursor.lexiconDocument (cursor : Cursor) : Decoded Lexicon := do
  let fields ← cursor.object ["schema", "cls"]
  let schema ← fields.required "schema"
  unless (← schema.string) == schemaId do
    schema.mustBe s!"\"{schemaId}\""
  pure { classes := ← classes (← fields.required "cls") }

/-- The lexicon in the field `lexicon` of a request: the documents `base`, `house` and
`local`, merged in this order. -/
def Fields.lexicon (fields : Fields) : Decoded Lexicon := do
  let documents ← (← fields.required "lexicon").object ["base", "house", "local"]
  let base ← (← documents.required "base").lexiconDocument
  let additions ← ["house", "local"].filterMapM fun name =>
    (documents.optional name).mapM (·.lexiconDocument)
  pure (additions.foldl Lexicon.merge base)

end Baroco.Wire
