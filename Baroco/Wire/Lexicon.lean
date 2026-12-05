import Std.Data.HashSet
import Baroco.Lexicon.Audit
import Baroco.Style.Rule
import Baroco.Syntax.UD
import Baroco.Wire.Reader

/-!
# Lexicon documents in a request

A request carries the lexicon in the field `lexicon`, as four documents:
`base` (required), `triggers`, `house` and `local` (optional). They merge in
this order. `schema/lexicon.json` describes one document. The MCP server
reads the documents from `lexicon/base.json`, `lexicon/triggers.json`,
`lexicon/house.json` and the local lexicon of the workspace, and does not
read their content.

A document can hold triggers in the field `trigger`: for a kind of
obligation, for a trigger, its properties. The document `triggers` holds the
starting triggers of the specification, appendix B. The properties are the
relations of a connective (`types`), the parts of speech of a narrow trigger
(`narrow`), the mark of a weak form of the kind `SCOPE` (`weak`), and the
mark of a correction form of the kind `NEGC` (`correction`).

A document can hold the senses of words, in the field `sense`: for a word
that the text uses in more than one sense, the ids of its senses.

A document can also hold the settings of the owner for style rules, in the
field `rules`: the severity, the budget, and the switch `off`.
-/

namespace Baroco.Wire

/-- Is `name` a class name: lower-case words with hyphens between them? -/
private def isClassName (name : String) : Bool :=
  !name.isEmpty && (name.splitOn "-").all fun word => !word.isEmpty && word.all Char.isLower

/-- Is `text` a form as the lexicon writes it: the key of a form, with no whitespace and no
`/`? -/
def isForm (text : String) : Bool :=
  !text.isEmpty && text == Source.formKey text && text.all fun c => !Source.isSpace c && c != '/'

/-- What a form is, for the text of a rejection. -/
def formRule : String :=
  "a form in lower case with no space and no \"/\", and with \"'\" for each apostrophe and " ++
  "\"-\" for each hyphen in a word"

/-- The parts of speech: the 17 tags of Universal Dependencies. -/
def partsOfSpeech : List String := Syntax.Upos.all.map (·.name)

/-- The form at a cursor. -/
private def form (cursor : Cursor) : Decoded String := do
  let text ← cursor.string
  if isForm text then pure text else cursor.mustBe formRule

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
    cursor.mustBe s!"{formRule}, or a lemma and a part of speech such as \"leverage/VERB\""

/-- The classes in the object at a cursor. -/
def Cursor.classes (cursor : Cursor) : Decoded (List (String × List Member)) :=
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
def Cursor.registers (cursor : Cursor) : Decoded (List (String × Register)) :=
  match cursor.value with
  | .obj fields => fields.toList.mapM fun (word, value) => do
      let place : Cursor := { path := s!"{cursor.path}.{word}", value }
      unless isForm word do
        throw <| badRequest <|
          s!"The field \"{cursor.path}\" has the word \"{word}\". A word must be {formRule}."
      let some register := Register.parse (← place.string)
        | place.mustBe "\"technical\", \"proper\", \"rare\" or \"plain\""
      pure (word, register)
  | _ => cursor.mustBe "an object"

/-- The senses in the object at a cursor: for each word, the ids of its senses. A word with
senses has two senses or more, each one time. -/
def Cursor.senses (cursor : Cursor) : Decoded (List (String × List String)) :=
  match cursor.value with
  | .obj fields => fields.toList.mapM fun (word, value) => do
      let place : Cursor := { path := s!"{cursor.path}.{word}", value }
      unless isForm word do
        throw <| badRequest <|
          s!"The field \"{cursor.path}\" has the word \"{word}\". A word must be {formRule}."
      let ids ← (← place.array).mapM (·.senseId)
      if ids.length < 2 || ids.eraseDups != ids then
        throw <| badRequest <|
          s!"The field \"{place.path}\" must name two senses or more, each one time: a word " ++
          "with one sense has no senses in the lexicon."
      pure (word, ids)
  | _ => cursor.mustBe "an object"

/-- The JSON form of the senses of some words: for each word, the ids of its senses. The
words are in the order of their keys. -/
def sensesJson (senses : List (String × List String)) : Lean.Json :=
  Lean.Json.mkObj <| senses.map fun (word, ids) =>
    (word, Lean.Json.arr (ids.map Lean.Json.str).toArray)

/-- The readers who decided registers, in the object at a cursor: for each word, the name of
the reader. `registered` holds the words that have a register in the same document. -/
private def deciders (registered : List String) (cursor : Cursor) :
    Decoded (List (String × String)) :=
  match cursor.value with
  | .obj fields => fields.toList.mapM fun (word, value) => do
      unless registered.contains word do
        throw <| badRequest <|
          s!"The field \"{cursor.path}\" has the word \"{word}\", and the document gives no " ++
          "register to this word."
      pure (word, ← Cursor.reader { path := s!"{cursor.path}.{word}", value })
  | _ => cursor.mustBe "an object"

/-- The readers who added members to classes, in the object at a cursor: for each class, for
each member, the name of the reader. `classes` holds the classes of the same document: a
member with a reader is a member of its class there. -/
private def adders (classes : List (String × List Member)) (cursor : Cursor) :
    Decoded (List (String × Member × String)) :=
  match cursor.value with
  | .obj fields => do
    let found ← fields.toList.mapM fun (name, value) => do
      let place : Cursor := { path := s!"{cursor.path}.{name}", value }
      match value with
      | .obj members => members.toList.mapM fun (text, reader) => do
          let item : Cursor := { path := s!"{place.path}.{text}", value := reader }
          let member ← entry { item with value := Lean.Json.str text }
          unless ((classes.lookup name).getD []).contains member do
            throw <| badRequest <|
              s!"The field \"{place.path}\" has the member \"{text}\", and the document does " ++
              s!"not have this member in the class \"{name}\"."
          pure (name, member, ← item.reader)
      | _ => place.mustBe "an object"
    pure found.flatten
  | _ => cursor.mustBe "an object"

/-- The forms of a trigger in the text of its key: forms with one space between each two of
them. Each is a form as the lexicon writes it, or `*` for any one word, which is not the
first form. -/
private def triggerForms (text : String) : Option (List String) :=
  let forms := text.splitOn " "
  if forms.head? != some Trigger.anyWord &&
      forms.all (fun part => part == Trigger.anyWord || isForm part) then some forms
  else none

/-- The trigger of the kind `kind` with the key `text` and the properties at a cursor: for a
connective, the relations that it can signal in the field `types`; for a narrow trigger, its
parts of speech in the field `narrow`; for a weak form of the kind `SCOPE`, the field `weak`
with the value `true`; for a correction form of the kind `NEGC`, the field `correction` with
the value `true`; for an end form of the kinds `CMP` and `RANGE`, the field `end` with the
value `true`. -/
private def trigger (kind : Oblig.Kind) (text : String) (forms : List String)
    (cursor : Cursor) : Decoded Trigger := do
  let fields ← cursor.object ["types", "narrow", "weak", "correction", "end"]
  let types ← match fields.optional "types" with
    | none => pure []
    | some typesCursor => do
      unless kind == .conn do
        throw <| badRequest <|
          s!"The field \"{typesCursor.path}\" is for a trigger of the kind CONN only."
      (← typesCursor.array).mapM fun item => do
        let some link := Oblig.Link.parse (← item.string)
          | item.mustBe s!"a relation: {alternatives (Oblig.Link.all.map (·.name))}"
        pure link
  let narrow ← match fields.optional "narrow" with
    | none => pure []
    | some narrowCursor => do
      let items ← narrowCursor.array
      if items.isEmpty then
        narrowCursor.mustBe s!"a list of one part of speech or more for the trigger \"{text}\""
      items.mapM fun item => do
        let some upos := Syntax.Upos.parse (← item.string)
          | item.mustBe "a part of speech of Universal Dependencies, such as \"PRON\""
        pure upos
  let mark (name : String) (only : List Oblig.Kind) (other : String) : Decoded Bool :=
    match fields.optional name with
    | none => pure false
    | some found => do
      unless only.contains kind do
        let kinds := match only with
          | [one] => s!"kind {one.name}"
          | _ => s!"kinds {" and ".intercalate (only.map Oblig.Kind.name)}"
        throw <| badRequest s!"The field \"{found.path}\" is for a form of the {kinds} only."
      unless (← found.bool) do
        found.mustBe s!"true: {other} has no such field"
      pure true
  let weak ← mark "weak" [.scope] "a form that is not weak"
  let correction ← mark "correction" [.negc] "a negation"
  let closing ← mark "end" [.cmp, .range] (if kind == .cmp then "a comparative" else "a start form")
  pure { kind, forms, types, narrow, weak, correction, closing }

/-- The triggers in the object at a cursor: for each kind, for each trigger, its
properties. -/
private def triggers (cursor : Cursor) : Decoded (List Trigger) :=
  match cursor.value with
  | .obj kinds => do
    let found ← kinds.toList.mapM fun (name, value) => do
      let withTriggers := (Oblig.Kind.all.filter (·.hasTriggers)).map (·.name)
      let some kind := (Oblig.Kind.parse name).filter (·.hasTriggers)
        | throw <| badRequest <|
            s!"The field \"{cursor.path}\" has the kind \"{name}\". The kinds with triggers " ++
            s!"are: {", ".intercalate withTriggers}."
      let place : Cursor := { path := s!"{cursor.path}.{name}", value }
      match value with
      | .obj entries => entries.toList.mapM fun (text, properties) => do
          let some forms := triggerForms text
            | throw <| badRequest <|
                s!"The field \"{place.path}\" has the trigger \"{text}\". A trigger is forms " ++
                "in lower case with one space between each two of them. The form \"*\" is " ++
                "any one word, and it is not the first form."
          trigger kind text forms { path := s!"{place.path}.{text}", value := properties }
      | _ => place.mustBe "an object"
    pure found.flatten
  | _ => cursor.mustBe "an object"

/-- The JSON form of some triggers: for each kind, for each trigger, its properties. -/
def triggersJson (all : List Trigger) : Lean.Json :=
  Lean.Json.mkObj <| Oblig.Kind.all.filterMap fun kind =>
    match all.filter (·.kind == kind) with
    | [] => none
    | found => some (kind.name, Lean.Json.mkObj <| found.map fun item =>
        (item.text, Lean.Json.mkObj <|
          (if item.types.isEmpty then [] else
            [("types", Lean.Json.arr (item.types.map fun link => (link.name : Lean.Json)).toArray)]) ++
          (if item.narrow.isEmpty then [] else
            [("narrow", Lean.Json.arr (item.narrow.map fun upos => (upos.name : Lean.Json)).toArray)]) ++
          (if item.weak then [("weak", (true : Lean.Json))] else []) ++
          (if item.correction then [("correction", (true : Lean.Json))] else []) ++
          (if item.closing then [("end", (true : Lean.Json))] else [])))

/-- The JSON form of a member of a class. -/
def memberJson : Member → Lean.Json
  | .form form => form
  | .tagged lemma upos => s!"{lemma}/{upos}"
  | .phrase forms => Lean.Json.arr (forms.map Lean.Json.str).toArray

/-- The words of a list of an audit, as a response has them. -/
def undecidedJson (words : List Undecided) : Lean.Json :=
  Lean.Json.arr (words.map fun word => Lean.Json.mkObj
    [("word", word.word), ("count", word.count), ("para", word.para.toString),
     ("span", Lean.Json.arr #[word.span.start, word.span.stop])]).toArray

/-- The lexicon in the document at a cursor. -/
def Cursor.lexiconDocument (cursor : Cursor) : Decoded Lexicon := do
  let fields ← cursor.object
    ["schema", "cls", "added", "register", "decided", "sense", "drop", "rules", "trigger"]
  let schema ← fields.required "schema"
  unless (← schema.string) == schemaId do
    schema.mustBe s!"\"{schemaId}\""
  let dropped ← match fields.optional "drop" with
    | some drop => drop.classes
    | none => pure []
  let classes ← (← fields.required "cls").classes
  let register ← match fields.optional "register" with
    | some register => register.registers
    | none => pure []
  pure {
    classes
    added := ← match fields.optional "added" with
      | some added => adders classes added
      | none => pure []
    register
    decided := ← match fields.optional "decided" with
      | some decided => deciders (register.map (·.1)) decided
      | none => pure []
    senses := ← match fields.optional "sense" with
      | some found => found.senses
      | none => pure []
    drops := dropped.flatMap fun (name, members) => members.map (name, ·)
    triggers := ← match fields.optional "trigger" with
      | some found => triggers found
      | none => pure [] }

/-- Some documents of a lexicon as one lexicon: they merge in their order. -/
def mergedLexicon (documents : List Lexicon) : Lexicon :=
  documents.foldl Lexicon.merge Lexicon.empty

/-- The names of the lexicon documents of a request, in the order in which they merge. -/
def lexiconDocuments : List String := ["base", "triggers", "house", "local"]

/-- The lexicon in the field `lexicon` of a request: the documents `base`, `triggers`,
`house` and `local`, merged in this order. -/
def Fields.lexicon (fields : Fields) : Decoded Lexicon := do
  let documents ← (← fields.required "lexicon").object lexiconDocuments
  let base ← (← documents.required "base").lexiconDocument
  let additions ← (lexiconDocuments.drop 1).filterMapM fun name =>
    (documents.optional name).mapM (·.lexiconDocument)
  pure (mergedLexicon (base :: additions))

/-- The names of the documents that the field `lexicon` of a request has, in the order in
which they merge. -/
def Fields.lexiconNames (fields : Fields) : Decoded (List String) := do
  let documents ← (← fields.required "lexicon").object lexiconDocuments
  pure (lexiconDocuments.filter fun name => (documents.optional name).isSome)

/-- The test for a member of the list of words at a cursor: a list of strings. The list of
common words has many words, so the test reads a hash set. -/
def Cursor.wordSet (cursor : Cursor) : Decoded (String → Bool) := do
  let words ← (← cursor.array).mapM (·.string)
  let set : Std.HashSet String := Std.HashSet.ofList words
  pure set.contains

/-- The name of the reaction to a hit of a rule. -/
def severityName : Style.Severity → String
  | .ban => "ban"
  | .warn => "warn"
  | .note => "note"

/-- The JSON form of a budget: `{"limit": 2}` for each document, `{"limit": 1, "per": 200}`
for each 200 words, or `{"limit": 1, "per": 10, "unit": "clauses"}` for each 10 clauses. -/
def budgetJson : Style.Budget → Lean.Json
  | .count limit => Lean.Json.mkObj [("limit", limit)]
  | .rate limit per => Lean.Json.mkObj [("limit", limit), ("per", per)]
  | .share limit per => Lean.Json.mkObj [("limit", limit), ("per", per), ("unit", "clauses")]

/-- The budget at a cursor. The field `unit` says what the field `per` counts: `words`,
which is also the unit with no field, or `clauses`. -/
private def budget (cursor : Cursor) : Decoded Style.Budget := do
  let fields ← cursor.object ["limit", "per", "unit"]
  let limit ← (← fields.required "limit").nat
  let unit ← (fields.optional "unit").mapM fun unitCursor => do
    let name ← unitCursor.string
    unless name == "words" || name == "clauses" do
      unitCursor.mustBe "\"words\" or \"clauses\""
    pure (unitCursor, name)
  match fields.optional "per", unit with
  | none, none => pure (.count limit)
  | none, some (unitCursor, _) =>
    throw <| badRequest <|
      s!"The field \"{unitCursor.path}\" needs the field \"per\": a budget for each " ++
      "document has no unit."
  | some perCursor, _ =>
    let per ← perCursor.nat
    let clauses := unit.any (·.2 == "clauses")
    if per == 0 then
      perCursor.mustBe <|
        s!"a whole number of {if clauses then "clauses" else "words"} that is 1 or more"
    pure (if clauses then .share limit per else .rate limit per)

/-- The setting of one rule at a cursor. -/
private def setting (cursor : Cursor) : Decoded Style.Setting := do
  let fields ← cursor.object ["severity", "budget", "off"]
  let severity ← (fields.optional "severity").mapM fun severityCursor => do
    match [Style.Severity.ban, .warn, .note].find? (severityName · == (← severityCursor.string)) with
    | some severity => pure severity
    | none => severityCursor.mustBe "\"ban\", \"warn\" or \"note\""
  pure {
    severity
    budget := ← (fields.optional "budget").mapM budget
    off := ← (fields.optional "off").mapM (·.bool) }

/-- The settings in the field `rules` of the lexicon document at a cursor. `known` are the
ids of the rules of the executable. -/
def documentSettings (known : List String) (cursor : Cursor) : Decoded Style.Settings := do
  let fields ← cursor.anyObject
  match fields.optional "rules" with
  | none => pure []
  | some rules =>
    match rules.value with
    | .obj entries => entries.toList.mapM fun (id, value) => do
        unless known.contains id do
          throw ⟨"unknown-rule",
            s!"The field \"{rules.path}\" has the rule id \"{id}\". No rule has this id."⟩
        pure (id, ← setting { path := s!"{rules.path}.{id}", value })
    | _ => rules.mustBe "an object"

/-- The settings of some lexicon documents as one list: a later document replaces the fields
that it gives. -/
def mergedSettings (documents : List Style.Settings) : Style.Settings :=
  documents.foldl Style.mergeSettings []

/-- The settings of the owner for the style rules, from the field `rules` of the lexicon
documents of a request. A later document replaces the fields that it gives. -/
def Fields.settings (fields : Fields) (known : List String) : Decoded Style.Settings := do
  let documents ← (← fields.required "lexicon").anyObject
  let each ← lexiconDocuments.filterMapM fun name =>
    (documents.optional name).mapM (documentSettings known)
  pure (mergedSettings each)

end Baroco.Wire
