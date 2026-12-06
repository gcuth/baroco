import Std.Data.HashSet
import Baroco.Lexicon.Audit
import Baroco.Style.Rule
import Baroco.Syntax.UD
import Baroco.Wire.Reader

/-!
# Lexicon documents in a request

A request carries the lexicon in the field `lexicon` as four documents: `base` (required),
and `triggers`, `house` and `local` (optional). They merge in that order.
`schema/lexicon.json` describes one document. The MCP server reads the documents from
`lexicon/base.json`, `lexicon/triggers.json`, `lexicon/house.json` and the workspace's local
lexicon, and passes them on without reading their content.

A document can hold triggers in the field `trigger`, keyed by obligation kind and then by
trigger, with the trigger's properties as the value. The `triggers` document holds the
starting set of triggers. The properties are the relations a connective can signal (`types`),
the parts of speech of a narrow trigger (`narrow`), the mark for a weak `SCOPE` form (`weak`),
the mark for a `NEGC` correction form (`correction`), and the mark for an end form of the
kinds `CMP` and `RANGE` (`end`).

A document can hold word senses in the field `sense`: for each word that the text uses in
more than one sense, the ids of its senses.

A document can also hold the owner's settings for style rules in the field `rules`: the
severity, the budget, and the switch `off`.
-/

namespace Baroco.Wire

/-- Whether `name` is a class name: lower-case words joined by hyphens. -/
private def isClassName (name : String) : Bool :=
  !name.isEmpty && (name.splitOn "-").all fun word => !word.isEmpty && word.all Char.isLower

/-- Whether `text` is a form as the lexicon writes it: equal to its own key, with no
whitespace and no `/`. -/
def isForm (text : String) : Bool :=
  !text.isEmpty && text == Source.formKey text && text.all fun c => !Source.isSpace c && c != '/'

/-- Describes a valid form, for rejection messages. -/
def formRule : String :=
  "a form in lower case with no space and no \"/\", and with \"'\" for each apostrophe and " ++
  "\"-\" for each hyphen in a word"

/-- The parts of speech: the 17 tags of Universal Dependencies. -/
def partsOfSpeech : List String := Syntax.Upos.all.map (·.name)

/-- The form at a cursor. -/
private def form (cursor : Cursor) : Decoded String := do
  let text ← cursor.string
  if isForm text then pure text else cursor.mustBe formRule

/-- The class member at a cursor: a form, a lemma with a part of speech, or a list of at least
two forms. -/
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
  /-- The rejection for a string that is not a valid class member. -/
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

/-- The registers in the object at a cursor: each word with its register. -/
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

/-- The senses in the object at a cursor: each word with the ids of its senses. A listed word
must have at least two senses, none repeated. -/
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

/-- Encodes word senses as a JSON object that maps each word to its sense ids, with the words
in key order. -/
def sensesJson (senses : List (String × List String)) : Lean.Json :=
  Lean.Json.mkObj <| senses.map fun (word, ids) =>
    (word, Lean.Json.arr (ids.map Lean.Json.str).toArray)

/-- Decodes who decided each register, from an object that maps words to reader names. Every
word must be in `registered`, the words that have a register in the same document. -/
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

/-- Decodes who added each class member, from an object that maps class names to objects that
map members to reader names. Every listed member must belong to its class in `classes`, the
classes of the same document. -/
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

/-- Splits a trigger key into its forms, which are separated by single spaces. Each is a form
as the lexicon writes it, or `*` for any single word; `*` cannot come first. -/
private def triggerForms (text : String) : Option (List String) :=
  let forms := text.splitOn " "
  if forms.head? != some Trigger.anyWord &&
      forms.all (fun part => part == Trigger.anyWord || isForm part) then some forms
  else none

/-- Decodes the trigger of kind `kind` with key `text` from the properties at a cursor. Every
property is optional: `types`, the relations a connective (`CONN`) can signal; `narrow`, the
parts of speech of a narrow trigger; and the marks `weak` (a weak `SCOPE` form),
`correction` (a `NEGC` correction form) and `end` (an end form of `CMP` or `RANGE`), each of
which can only be `true`. -/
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

/-- Decodes the triggers in the object at a cursor, keyed by kind and then by trigger. -/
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

/-- Encodes triggers as a JSON object keyed by kind and then by trigger, with each trigger's
properties as the value. -/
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

/-- Encodes a class member. -/
def memberJson : Member → Lean.Json
  | .form form => form
  | .tagged lemma upos => s!"{lemma}/{upos}"
  | .phrase forms => Lean.Json.arr (forms.map Lean.Json.str).toArray

/-- An audit's list of undecided words, as response JSON. -/
def undecidedJson (words : List Undecided) : Lean.Json :=
  Lean.Json.arr (words.map fun word => Lean.Json.mkObj
    [("word", word.word), ("count", word.count), ("para", word.para.toString),
     ("span", Lean.Json.arr #[word.span.start, word.span.stop])]).toArray

/-- Decodes the lexicon document at a cursor. -/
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

/-- Merges lexicon documents into one lexicon, in list order. -/
def mergedLexicon (documents : List Lexicon) : Lexicon :=
  documents.foldl Lexicon.merge Lexicon.empty

/-- Names of the lexicon documents in a request, in merge order. -/
def lexiconDocuments : List String := ["base", "triggers", "house", "local"]

/-- The lexicon in the request field `lexicon`: the documents `base`, `triggers`, `house` and
`local`, merged in that order. -/
def Fields.lexicon (fields : Fields) : Decoded Lexicon := do
  let documents ← (← fields.required "lexicon").object lexiconDocuments
  let base ← (← documents.required "base").lexiconDocument
  let additions ← (lexiconDocuments.drop 1).filterMapM fun name =>
    (documents.optional name).mapM (·.lexiconDocument)
  pure (mergedLexicon (base :: additions))

/-- Names of the documents present in the request field `lexicon`, in merge order. -/
def Fields.lexiconNames (fields : Fields) : Decoded (List String) := do
  let documents ← (← fields.required "lexicon").object lexiconDocuments
  pure (lexiconDocuments.filter fun name => (documents.optional name).isSome)

/-- Decodes the list of strings at a cursor into a membership test. The list of common words
is long, so the test uses a hash set. -/
def Cursor.wordSet (cursor : Cursor) : Decoded (String → Bool) := do
  let words ← (← cursor.array).mapM (·.string)
  let set : Std.HashSet String := Std.HashSet.ofList words
  pure set.contains

/-- Wire name of a rule severity. -/
def severityName : Style.Severity → String
  | .ban => "ban"
  | .warn => "warn"
  | .note => "note"

/-- Encodes a budget: `{"limit": 2}` per document, `{"limit": 1, "per": 200}` per 200 words,
or `{"limit": 1, "per": 10, "unit": "clauses"}` per 10 clauses. -/
def budgetJson : Style.Budget → Lean.Json
  | .count limit => Lean.Json.mkObj [("limit", limit)]
  | .rate limit per => Lean.Json.mkObj [("limit", limit), ("per", per)]
  | .share limit per => Lean.Json.mkObj [("limit", limit), ("per", per), ("unit", "clauses")]

/-- Decodes the budget at a cursor. The field `unit` says what `per` counts: `words` (the
default) or `clauses`. `unit` requires `per`, and `per` must be at least 1. -/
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

/-- Decodes the setting of one rule at a cursor. -/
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

/-- Decodes the settings in the field `rules` of the lexicon document at a cursor. `known`
lists the rule ids that the executable defines; any other id is rejected. -/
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

/-- Merges the settings of several lexicon documents into one list. A later document
overrides the fields it sets. -/
def mergedSettings (documents : List Style.Settings) : Style.Settings :=
  documents.foldl Style.mergeSettings []

/-- The owner's style-rule settings, taken from the field `rules` of every lexicon document in
the request. A later document overrides the fields it sets. -/
def Fields.settings (fields : Fields) (known : List String) : Decoded Style.Settings := do
  let documents ← (← fields.required "lexicon").anyObject
  let each ← lexiconDocuments.filterMapM fun name =>
    (documents.optional name).mapM (documentSettings known)
  pure (mergedSettings each)

end Baroco.Wire
