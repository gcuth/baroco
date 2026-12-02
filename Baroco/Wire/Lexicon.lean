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

/-- The parts of speech: the 17 tags of Universal Dependencies. -/
def partsOfSpeech : List String :=
  ["ADJ", "ADP", "ADV", "AUX", "CCONJ", "DET", "INTJ", "NOUN", "NUM", "PART", "PRON", "PROPN",
   "PUNCT", "SCONJ", "SYM", "VERB", "X"]

/-- The form at a cursor. -/
private def form (cursor : Cursor) : Decoded String := do
  let text ← cursor.string
  if isForm text then pure text
  else cursor.mustBe "a form in lower case with no space and no \"/\""

/-- The member of a class at a cursor: a form, a lemma with a part of speech, or a list of
two forms or more. -/
private def entry (cursor : Cursor) : Decoded Member :=
  match cursor.value with
  | .arr _ => do
    let forms ← (← cursor.array).mapM form
    if forms.length < 2 then cursor.mustBe "a list of two forms or more"
    pure (.phrase forms)
  | _ => do
    match (← cursor.string).splitOn "/" with
    | [text] =>
      if isForm text then pure (.form text) else rejectEntry
    | [lemma, upos] =>
      if isForm lemma && partsOfSpeech.contains upos then pure (.tagged lemma upos)
      else rejectEntry
    | _ => rejectEntry
where
  /-- The rejection for a string that is not a member of a class. -/
  rejectEntry {α : Type} : Decoded α :=
    cursor.mustBe <|
      "a form in lower case with no space, or a lemma and a part of speech such as " ++
      "\"leverage/VERB\""

/-- The classes in the object at a cursor. -/
private def classes (cursor : Cursor) : Decoded (List (String × List Member)) :=
  match cursor.value with
  | .obj fields => fields.toList.mapM fun (name, value) => do
      unless isClassName name do
        throw <| badRequest <|
          s!"The field \"{cursor.path}\" has the class name \"{name}\". A class name must be " ++
          "lower-case words with hyphens between them, such as \"grand-noun\"."
      let members ← Cursor.array { path := s!"{cursor.path}.{name}", value }
      pure (name, ← members.mapM entry)
  | _ => cursor.mustBe "an object"

/-- The registers in the object at a cursor: for each word, the name of its register. -/
private def registers (cursor : Cursor) : Decoded (List (String × Register)) :=
  match cursor.value with
  | .obj fields => fields.toList.mapM fun (word, value) => do
      let place : Cursor := { path := s!"{cursor.path}.{word}", value }
      unless isForm word do
        throw <| badRequest <|
          s!"The field \"{cursor.path}\" has the word \"{word}\". A word must be a form in " ++
          "lower case with no space and no \"/\"."
      let some register := Register.parse (← place.string)
        | place.mustBe "\"technical\", \"proper\", \"rare\" or \"plain\""
      pure (word, register)
  | _ => cursor.mustBe "an object"

/-- The JSON form of a member of a class. -/
def memberJson : Member → Lean.Json
  | .form form => form
  | .tagged lemma upos => s!"{lemma}/{upos}"
  | .phrase forms => Lean.Json.arr (forms.map Lean.Json.str).toArray

/-- The lexicon in the document at a cursor. -/
def Cursor.lexiconDocument (cursor : Cursor) : Decoded Lexicon := do
  let fields ← cursor.object ["schema", "cls", "register", "drop"]
  let schema ← fields.required "schema"
  unless (← schema.string) == schemaId do
    schema.mustBe s!"\"{schemaId}\""
  let dropped ← match fields.optional "drop" with
    | some drop => classes drop
    | none => pure []
  pure {
    classes := ← classes (← fields.required "cls")
    register := ← match fields.optional "register" with
      | some register => registers register
      | none => pure []
    drops := dropped.flatMap fun (name, members) => members.map (name, ·) }

/-- The lexicon in the field `lexicon` of a request: the documents `base`, `house` and
`local`, merged in this order. -/
def Fields.lexicon (fields : Fields) : Decoded Lexicon := do
  let documents ← (← fields.required "lexicon").object ["base", "house", "local"]
  let base ← (← documents.required "base").lexiconDocument
  let additions ← ["house", "local"].filterMapM fun name =>
    (documents.optional name).mapM (·.lexiconDocument)
  pure (additions.foldl Lexicon.merge (Lexicon.empty.merge base))

end Baroco.Wire
