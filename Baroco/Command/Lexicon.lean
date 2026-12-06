import Baroco.Command.Version
import Baroco.Lexicon.Audit
import Baroco.Wire.Annotations
import Baroco.Wire.Document
import Baroco.Wire.Lexicon
import Baroco.Wire.Log

/-!
# The `lexicon` subcommand

`lexicon` shows the lexicon of a request and compares a document with it. The `op` field names
the operation.

`get` returns the merged lexicon: the members of every class, the register of every word that
has one, the senses of every term that has them, the drops, and the triggers. Given a class name
in `cls`, the `classes` field and the text show only that class; the other fields are the same.

`audit` lists the words of a version of a document that nobody has classified: words that are
not in the list of common words, have no register and belong to no class. The request carries
the list of common words in `common`. Given the version's syntax annotations in `syntax`, the
audit reads lemmas, and also lists the verbs without a decision on the class `animate` and the
nouns that look like nominalisations without a decision on the class `nominal`.
`Baroco/Lexicon/Audit.lean` describes the audit.

`put` records a reader's decisions about words: the register of a word, a member of a class, or
the senses of a technical term. The response carries the new local document in `local`, which
records the reader's name with every register and every new member of a class, but not with
senses. The MCP server stores this document as the workspace's local lexicon.
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source

/-- Class names of a lexicon, sorted. -/
private def classNames (lexicon : Lexicon) : List String :=
  sortBy (· < ·) (lexicon.classes.map (·.1))

/-- The `classes` field of a response: the members of every class in `names`. -/
private def classesJson (lexicon : Lexicon) (names : List String) : Json :=
  Json.mkObj <| names.map fun name =>
    (name, Json.arr ((lexicon.entries name).map Wire.memberJson).toArray)

/-- The `get` operation: the merged lexicon, or one of its classes. -/
private def get (fields : Wire.Fields) (lexicon : Lexicon) : Wire.Decoded (List (String × Json)) := do
  let names := classNames lexicon
  let registers := sortBy (fun first second => first.1 < second.1) lexicon.register
  let senses := sortBy (fun first second => first.1 < second.1) lexicon.senses
  let chosen ← (fields.optional "cls").mapM fun cursor => do
    let name ← cursor.string
    unless names.contains name do
      throw ⟨"unknown-class",
        s!"The lexicon has no class \"{name}\". The classes are: {", ".intercalate names}."⟩
    pure name
  let shown := (chosen.map fun name => [name]).getD names
  let text := match chosen with
    | some name =>
      [s!"Class {name}: {counted (lexicon.entries name).length "member"}.",
       ", ".intercalate ((lexicon.entries name).map (·.text))]
    | none =>
      [s!"The lexicon has {names.length} class{if names.length == 1 then "" else "es"}, " ++
       s!"{counted registers.length "register"} and {counted lexicon.drops.length "drop"}."] ++
      (names.map fun name => s!"{name}: {counted (lexicon.entries name).length "member"}") ++
      (if registers.isEmpty then [] else
        [s!"Registers: {", ".intercalate (registers.map fun (word, register) =>
          s!"{word} ({register.toString})")}."]) ++
      (if senses.isEmpty then [] else
        [s!"Senses: {"; ".intercalate (senses.map fun (word, ids) =>
          s!"{word} ({", ".intercalate ids})")}."]) ++
      (if lexicon.drops.isEmpty then [] else
        [s!"Drops: {", ".intercalate (lexicon.drops.map fun (name, member) =>
          s!"{member.text} from {name}")}."]) ++
      (match Oblig.Kind.all.filterMap fun kind =>
          match (lexicon.triggers.filter (·.kind == kind)).length with
          | 0 => none
          | count => some s!"{kind.name} {count}" with
       | [] => []
       | counts => [s!"Triggers: {", ".intercalate counts}."])
  pure [
    ("classes", classesJson lexicon shown),
    ("register", Json.mkObj (registers.map fun (word, register) => (word, register.toString))),
    ("sense", Wire.sensesJson senses),
    ("drops", Json.arr (lexicon.drops.map fun (name, member) =>
      Json.mkObj [("cls", name), ("member", Wire.memberJson member)]).toArray),
    ("triggers", Wire.triggersJson lexicon.triggers),
    ("text", "\n".intercalate text)]

/-- Text lines for the words of one audit list: one line per word, for at most
`Wire.findingLimit` words. -/
private def wordLines (words : List Undecided) : List String :=
  let rest := words.length - Wire.findingLimit
  ((words.take Wire.findingLimit).map fun word =>
    s!"{word.word}: {counted word.count "place"}, first in {word.para} " ++
    s!"[{word.span.start}, {word.span.stop})") ++
  (if rest == 0 then [] else
    [s!"... and {counted rest "more word"}. The structured content has each word."])

/-- Text lines for an audit list that needs the syntax layer. `all` is the line for when every
word has a decision, `some` introduces the words without one, and `advice` says what to do with
them. -/
private def classLines (words : List Undecided) (all some advice : String) : List String :=
  if words.isEmpty then [all] else [s!"{some}: {words.length}."] ++ wordLines words ++ [advice]

/-- The `audit` operation: the words of a version of a document that nobody has classified. -/
private def auditOp (fields : Wire.Fields) (lexicon : Lexicon) :
    Wire.Decoded (List (String × Json)) := do
  let docCursor ← fields.required "doc"
  let some handle := Wire.Handle.parse (← docCursor.string)
    | docCursor.mustBe "a handle such as \"essay-3f9a@v001\""
  let document ← fields.document
  let isCommon ← (← fields.required "common").wordSet
  let layer := Wire.currentAnnotations document.blocks (← fields.annotations document)
  let found := audit isCommon lexicon document.blocks fun id =>
    (layer.find? (·.block.id == id)).map (·.rows)
  let inForce := Wire.inForce document.blocks layer
  let gaps := (document.blocks.filter fun block =>
    !block.words.isEmpty && !inForce.any (·.1 == block.id)).map (·.id.toString)
  let words := match found.words.length with
    | 0 => [s!"Audit of {handle}: each word is in the list of common words or has a register."]
    | total =>
      [s!"Audit of {handle}: {counted total "word"} {if total == 1 then "is" else "are"} not in " ++
       s!"the list of common words and {if total == 1 then "has" else "have"} no register."] ++
      wordLines found.words ++
      [s!"{if total == 1 then "It needs" else "Each of them needs"} a register in the local " ++
       "lexicon: technical, proper, rare or plain."]
  let classes :=
    if inForce.isEmpty then
      ["The audit of the verbs and of the nouns needs the layer syntax: no paragraph has an " ++
       "annotation in force."]
    else
      classLines found.verbs "Each verb has a decision on the class animate."
        "Verbs with no decision on the class animate"
        ("Add each verb that only a person does to the class animate, and give each other " ++
         "verb a register.") ++
      classLines found.nouns
        "Each noun that looks like a nominalisation has a decision on the class nominal."
        "Nouns that look like nominalisations, with no decision on the class nominal"
        ("Add each noun that names an action to the class nominal, and give each other noun " ++
         "a register.") ++
      Wire.inForceLines inForce ++
      (if gaps.isEmpty then [] else
        [s!"The audit did not read the verbs and the nouns of {", ".intercalate gaps}: no " ++
         "syntax annotation is in force there."])
  pure [
    ("doc", handle.toString),
    ("undecided", Wire.undecidedJson found.words),
    ("verbs", Wire.undecidedJson found.verbs),
    ("nouns", Wire.undecidedJson found.nouns),
    ("in_force", Wire.inForceJson inForce),
    ("text", "\n".intercalate (words ++ classes))]

/-- Field `name` of a JSON object, or an empty object if there is no such field. -/
private def objectAt (value : Json) (name : String) : Json :=
  ((value.getObjVal? name).toOption).getD (Json.mkObj [])

/-- Parses the members that a request adds to classes, in the `cls` field of its entries. A
member is a form, or a lemma with a part of speech. A member that a lexicon document drops from
its class must stay out of it, so a request that adds one is rejected with the code
`dropped-member`. The result lists each member once. -/
private def additions (lexicon : Lexicon) (cursor : Wire.Cursor) :
    Wire.Decoded (List (String × List Member)) := do
  let classes ← cursor.classes
  classes.forM fun (name, members) =>
    members.zipIdx.forM fun (member, index) => do
      if member matches .phrase _ then
        Wire.Cursor.mustBe { cursor with path := s!"{cursor.path}.{name}[{index}]" } <|
          "a form or a lemma with a part of speech: the owner writes a member of more than " ++
          "one word in a lexicon file"
      if lexicon.drops.contains (name, member) then
        throw ⟨"dropped-member",
          s!"The field \"{cursor.path}.{name}\" has the member \"{member.text}\", and a " ++
          "lexicon document drops this member from the class. Only the owner can remove a " ++
          "drop from a lexicon file."⟩
  pure (classes.map fun (name, members) => (name, members.eraseDups))

/--
The `put` operation: records a reader's decisions in the local document.

A decision is the register of a word (in the `register` field of the entries), a member of a
class (in `cls`), or the senses of a technical term (in `sense`). The new local document records
every register, and every member that its class does not already have in the lexicon, with the
reader's name. A member that the class already has is not new, and the document does not change
for it. The document records the senses of every term in the request. Only a technical term has
senses: a request with senses for any other word is rejected with the code `not-a-term`.
-/
private def put (fields : Wire.Fields) (lexicon : Lexicon) : Wire.Decoded (List (String × Json)) := do
  let reader ← (← fields.required "reader").reader
  let entriesCursor ← fields.required "entries"
  let entries ← entriesCursor.object ["register", "cls", "sense"]
  let decided ← match entries.optional "register" with
    | some cursor => cursor.registers
    | none => pure []
  let added ← match entries.optional "cls" with
    | some cursor => additions lexicon cursor
    | none => pure []
  let members := added.flatMap fun (name, members) => members.map (name, ·)
  let sensed ← match entries.optional "sense" with
    | some cursor => cursor.senses
    | none => pure []
  if decided.isEmpty && members.isEmpty && sensed.isEmpty then
    throw <| Wire.badRequest <|
      s!"The field \"{entriesCursor.path}\" must give one decision at least: a register for " ++
      "a word in \"register\", a member for a class in \"cls\", or the senses of a term in " ++
      "\"sense\"."
  sensed.forM fun (word, _) => do
    unless ((decided.lookup word) <|> lexicon.registerOf word) == some .technical do
      throw ⟨"not-a-term",
        s!"The field \"{entriesCursor.path}.sense\" has the word \"{word}\", and this word " ++
        "does not have the register \"technical\". Only a technical term has senses: give " ++
        "the register in the field \"register\" of the same request."⟩
  let isNew (name : String) (member : Member) : Bool := !(lexicon.entries name).contains member
  let fresh := members.filter fun (name, member) => isNew name member
  let documents ← (← fields.required "lexicon").anyObject
  let before : Json := ((documents.optional "local").map (·.value)).getD <|
    Json.mkObj [("schema", Wire.schemaId), ("cls", Json.mkObj [])]
  let registers := decided.foldl (init := objectAt before "register") fun all (word, register) =>
    all.setObjVal! word register.toString
  let deciders := decided.foldl (init := objectAt before "decided") fun all (word, _) =>
    all.setObjVal! word reader
  let classes := fresh.foldl (init := objectAt before "cls") fun all (name, member) =>
    let had := (((all.getObjVal? name).toOption.bind fun value => value.getArr?.toOption).getD #[])
    all.setObjVal! name (Json.arr (had.push (Wire.memberJson member)))
  let adders := fresh.foldl (init := objectAt before "added") fun all (name, member) =>
    all.setObjVal! name ((objectAt all name).setObjVal! member.text reader)
  let withRegisters :=
    if decided.isEmpty then before
    else (before.setObjVal! "register" registers).setObjVal! "decided" deciders
  let withMembers :=
    if fresh.isEmpty then withRegisters
    else (withRegisters.setObjVal! "cls" classes).setObjVal! "added" adders
  let «local» :=
    if sensed.isEmpty then withMembers
    else withMembers.setObjVal! "sense" <|
      sensed.foldl (init := objectAt before "sense") fun all (word, ids) =>
        all.setObjVal! word (Json.arr (ids.map Json.str).toArray)
  let total := decided.length + members.length + sensed.length
  let text :=
    s!"Recorded {counted total "decision"} of the reader {reader} in the local lexicon." ::
    (decided.map fun (word, register) =>
      s!"{word}: {register.toString}" ++
      ((lexicon.registerOf word).map fun earlier => s!" (before: {earlier.toString})").getD "") ++
    (members.map fun (name, member) =>
      s!"{member.text}: class {name}" ++ (if isNew name member then "" else " (a member before)")) ++
    sensed.map fun (word, ids) =>
      s!"{word}: senses {", ".intercalate ids}" ++
      (match lexicon.sensesOf word with
       | [] => ""
       | earlier => s!" (before: {", ".intercalate earlier})")
  pure [
    ("local", «local»),
    ("decisions", Json.arr <| List.toArray <|
      (decided.map fun (word, register) => Json.mkObj <|
        [("word", (word : Json)), ("register", register.toString), ("reader", reader)] ++
        ((lexicon.registerOf word).map fun earlier =>
          ("before", (earlier.toString : Json))).toList) ++
      (members.map fun (name, member) => Json.mkObj <|
        [("cls", (name : Json)), ("member", member.text), ("reader", reader)] ++
        (if isNew name member then [] else [("before", (true : Json))])) ++
      sensed.map fun (word, ids) => Json.mkObj <|
        [("word", (word : Json)), ("senses", Json.arr (ids.map Json.str).toArray),
         ("reader", reader)] ++
        (match lexicon.sensesOf word with
         | [] => []
         | earlier => [("before", Json.arr (earlier.map Json.str).toArray)])),
    ("text", "\n".intercalate text)]

/-- The `lexicon` subcommand. -/
def lexicon : Wire.Handler := fun request => do
  let top := Wire.Cursor.top request
  let opCursor ← (← top.anyObject).required "op"
  let op ← opCursor.string
  let result ← match op with
    | "get" => do
      let fields ← top.object ["op", "lexicon", "cls"]
      get fields (← fields.lexicon)
    | "audit" => do
      let fields ← top.object (["op", "lexicon", "doc", "common", "syntax"] ++ Wire.documentFields)
      auditOp fields (← fields.lexicon)
    | "put" => do
      let fields ← top.object ["op", "lexicon", "entries", "reader"]
      put fields (← fields.lexicon)
    | _ => opCursor.mustBe "\"get\", \"audit\" or \"put\""
  pure <| Json.mkObj (("op", (op : Json)) :: result)

end Baroco.Command
