import Baroco.Read.Intent
import Baroco.Wire.Lexicon
import Baroco.Wire.Reading

/-!
# Intent sheet JSON

`schema/intent.json` describes the record of a stored sheet. An `intent_put` request carries
the parts of a sheet as its fields, and every part is optional. The workspace record always
holds every part, except that the thesis appears only if the author gave one. It also holds
the stamp of each paragraph whose words the sheet names.

The place of a thesis or a claim is in the field `at`. A request may set it to `null`; a
record omits the field when the author gave no place.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Source
open Baroco.Oblig
open Baroco.Read

/-- The gloss at a cursor: a string with at least one character that is not whitespace. -/
private def gloss (cursor : Cursor) : Decoded String := do
  let text ← cursor.string
  if text.trimAscii.isEmpty then cursor.mustBe "a text with one character or more" else pure text

/-- The place in the optional field `at` of an object. -/
private def placeAt (fields : Fields) : Decoded (Option Place) :=
  (fields.optional "at").mapM (·.place)

/-- The thesis at a cursor. -/
private def thesis (cursor : Cursor) : Decoded Thesis := do
  let fields ← cursor.object ["gloss", "at"]
  pure { gloss := ← gloss (← fields.required "gloss"), place := ← placeAt fields }

/-- The claim at a cursor. -/
private def claim (cursor : Cursor) : Decoded Claim := do
  let fields ← cursor.object ["id", "gloss", "at", "supported_by"]
  pure {
    id := ← (fields.optional "id").mapM (·.id)
    gloss := ← gloss (← fields.required "gloss")
    place := ← placeAt fields
    supportedBy := ← match fields.optional "supported_by" with
      | some found => do (← found.array).mapM (·.id)
      | none => pure [] }

/-- Describes a valid referent key, for error messages. -/
private def referentRule : String :=
  "the id of an obligation of the kind REF, such as \"O:p03:REF:21\""

/-- Decodes the referents in the object at a cursor, sorted by obligation. -/
private def referents (cursor : Cursor) : Decoded (List (Key × Place)) := do
  let fields ← cursor.anyObject
  let found ← fields.fields.toList.mapM fun (name, _) => do
    match (Key.parse name).filter (·.kind == .ref) with
    | some key => pure (key, ← (← fields.required name).place)
    | none => throw <| badRequest <|
        s!"The field \"{cursor.path}\" has the name \"{name}\", which is not {referentRule}."
  pure (sortBy (fun first second => first.1.isBefore second.1) found)

/-- Whether `text` is an opponent id: a holder name that is not in the closed list of holder
words. -/
def isOpponentId (text : String) : Bool :=
  isHolder text && !(Holder.words.map (·.name)).contains text

/-- The opponent at a cursor: an id and at least one paragraph. -/
private def opponent (cursor : Cursor) : Decoded Opponent := do
  let fields ← cursor.object ["id", "paras"]
  let id ← fields.required "id"
  let name ← id.string
  unless isOpponentId name do
    id.mustBe <|
      "the id of an opponent, such as \"humean\": letters, digits and the characters \"_\", " ++
      "\":\", \".\" and \"-\", with a letter or a digit first. The words " ++
      s!"{alternatives (Holder.words.map (·.name))} are no ids of opponents"
  let paras ← fields.required "paras"
  let ids ← (← paras.array).mapM (·.paraId)
  if ids.isEmpty then
    throw <| badRequest s!"The field \"{paras.path}\" must name one paragraph at least."
  pure { id := name, paras := ids }

/-- Whether `text` is a term as a sheet writes it: one or more words separated by single
spaces, each a form as the lexicon writes it. Such a form is lower-case, with `'` for every
apostrophe and `-` for every hyphen. -/
def isTerm (text : String) : Bool := (text.splitOn " ").all isForm

/-- Decodes the terms in the object at a cursor, each with the author's note, sorted by
term. -/
private def terms (cursor : Cursor) : Decoded (List (String × String)) := do
  let fields ← cursor.anyObject
  fields.fields.toList.mapM fun (name, _) => do
    unless isTerm name do
      throw <| badRequest <|
        s!"The field \"{cursor.path}\" has the name \"{name}\", which is not a term: one " ++
        "word or more in lower case, with one space between two words."
    pure (name, ← gloss (← fields.required name))

/-- The field names of the parts of a sheet. -/
def intentFields : List String := ["thesis", "claims", "referents", "opponents", "terms"]

/-- Decodes a sheet from the fields of an object. A missing part is empty. -/
def Fields.intent (fields : Fields) : Decoded Intent := do
  pure {
    thesis := ← (fields.optional "thesis").mapM thesis
    claims := ← match fields.optional "claims" with
      | some found => do (← found.array).mapM claim
      | none => pure []
    referents := ← match fields.optional "referents" with
      | some found => referents found
      | none => pure []
    opponents := ← match fields.optional "opponents" with
      | some found => do (← found.array).mapM opponent
      | none => pure []
    terms := ← match fields.optional "terms" with
      | some found => terms found
      | none => pure [] }

/-- The field `at`, present only if the author gave a place. -/
private def atField (place : Option Place) : List (String × Json) :=
  (place.map fun found => ("at", placeJson found)).toList

/-- Encodes a sheet as JSON fields. A sheet without a thesis has no field `thesis`. -/
def intentJson (intent : Intent) : List (String × Json) :=
  (intent.thesis.map fun found =>
    ("thesis", Json.mkObj (("gloss", (found.gloss : Json)) :: atField found.place))).toList ++
  [("claims", Json.arr (intent.claims.map fun found => Json.mkObj <|
      (found.id.map fun id => ("id", (id : Json))).toList ++
      [("gloss", (found.gloss : Json))] ++ atField found.place ++
      (if found.supportedBy.isEmpty then [] else
        [("supported_by", Json.arr (found.supportedBy.map Json.str).toArray)])).toArray),
   ("referents", Json.mkObj (intent.referents.map fun (key, place) =>
      (key.toString, placeJson place))),
   ("opponents", Json.arr (intent.opponents.map fun found => Json.mkObj
      [("id", found.id),
       ("paras", Json.arr (found.paras.map fun para => (para.toString : Json)).toArray)]).toArray),
   ("terms", Json.mkObj (intent.terms.map fun (term, note) => (term, (note : Json))))]

/-- How many items each part of a sheet holds (for the thesis, whether there is one), as
response JSON. -/
def intentCounts (intent : Intent) : Json :=
  Json.mkObj [("thesis", intent.thesis.isSome), ("claims", intent.claims.length),
    ("referents", intent.referents.length), ("opponents", intent.opponents.length),
    ("terms", intent.terms.length)]

/-- Decodes the stored sheet in the record at a cursor. The record must hold every part except
the thesis, which is present only if the author gave one. -/
def Cursor.storedIntent (cursor : Cursor) : Decoded StoredIntent := do
  let fields ← cursor.object (["schema", "paras"] ++ intentFields)
  let schema ← fields.required "schema"
  unless (← schema.string) == schemaId do
    schema.mustBe s!"\"{schemaId}\""
  for name in ["claims", "referents", "opponents", "terms"] do
    if (fields.optional name).isNone then
      throw <| badRequest s!"The record at \"{cursor.path}\" has no part \"{name}\"."
  pure { intent := ← fields.intent, stamps := ← (← fields.required "paras").stamps }

/-- Encodes the record of a stored sheet. -/
def storedIntentJson (stored : StoredIntent) : Json :=
  Json.mkObj (stampFields stored.stamps ++ intentJson stored.intent)

/-- The stored sheet in the request field `intent`, if present. The MCP server fills it from
the version's `intent.json`. -/
def Fields.storedIntent (fields : Fields) : Decoded (Option StoredIntent) :=
  (fields.optional "intent").mapM (·.storedIntent)

/-- The intent sheet that the checks use: the part of the stored sheet that is still current
for `blocks`, and the paragraphs that are stale for it. `none` if the version has no stored
sheet. -/
def currentIntent (blocks : List Block) (stored : Option StoredIntent) :
    Option (Intent × List ParaId) :=
  stored.map (·.current (stampOf blocks))

/-- The state of a version's intent sheet, as response JSON: `absent`, or `current` or
`stale` with the part sizes of the current part and the list of stale paragraphs. -/
def sheetJson : Option (Intent × List ParaId) → Json
  | none => Json.mkObj [("state", "absent")]
  | some (intent, stale) =>
    Json.mkObj
      [("state", if stale.isEmpty then "current" else "stale"),
       ("counts", intentCounts intent),
       ("stale", Json.arr (stale.map fun para => (para.toString : Json)).toArray)]

end Baroco.Wire
