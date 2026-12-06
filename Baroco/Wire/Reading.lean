import Baroco.Logic.Parse
import Baroco.Read.Stored
import Baroco.Read.Wf
import Baroco.Wire.Blocks
import Baroco.Wire.Reader

/-!
# The JSON form of a reading

`schema/reading.json` describes the format (the specification, section 7.4).
A reading has the record of its reader and the sections `chains`, `units`,
`answers`, `map` and `gist`. A request of `reading_put` has the same fields,
so the decoder reads them from the fields of an object.

The section `map` is the argument map: the propositions as an object by id,
the steps and the attacks as lists, and the thesis. A step says if the text
signals it, so its field `marker` is necessary: the id of an obligation of
the kind `CONN`, or `null`. The record of a reading with an empty map has no
field `map`.

The section `answers` is an object: the id of an obligation, and the answer.
The form of an answer is the form of the kind in the id. The decoder gives
the answers in the order of the obligations, so a reading that the server
merged is the same after it is written and read again.

The record of a stored reading has the reading and, in the field `paras`,
the stamp of each paragraph that the reading reads: the SHA-256 of the text
of the paragraph. The executable writes this record, and the MCP server keeps
it as the file of the reader.

A fault of the form of a reading has the code `bad-request`, and the schema
rejects the same reading. A reading with the right form can still name a unit
that it does not have, or words that its paragraph does not have. A check of
the reading reports such a fault as a finding.
-/

namespace Baroco.Wire

open Lean (Json)
open Baroco.Source
open Baroco.Oblig
open Baroco.Read

/-! ## Ids -/

/-- The words that are no ids: the names of the root context and of a delivery outside the
text. -/
def reservedIds : List String := [Ctx.rootName, "outside"]

/-- Is `text` the id of a chain or of a unit: an ASCII letter, and then ASCII letters,
digits, hyphens and underscores? A reserved word is no id. -/
def isId (text : String) : Bool :=
  match text.toList with
  | first :: rest =>
    first.isAlpha && rest.all (fun c => c.isAlphanum || c == '-' || c == '_') &&
    !reservedIds.contains text
  | [] => false

/-- What an id must be, for a message. -/
def idRule : String :=
  "an id: a letter, and then letters, digits, hyphens and underscores, such as \"u1\". " ++
  "The words \"root\" and \"outside\" are no ids"

/-- The id at a cursor. -/
def Cursor.id (cursor : Cursor) : Decoded String :=
  match cursor.value with
  | .str text => if isId text then pure text else cursor.mustBe idRule
  | _ => cursor.mustBe idRule

/-- The ids in the list at a cursor. -/
private def ids (cursor : Cursor) : Decoded (List String) := do
  (← cursor.array).mapM (·.id)

/-- Is `text` the name of a holder: a word of the closed list, or the id of an opponent or of
a source? Such an id has the form of a citation key. -/
def isHolder (text : String) : Bool := isCitationKey text

/-- The holder at a cursor. -/
private def holder (cursor : Cursor) : Decoded Holder := do
  let text ← cursor.string
  unless isHolder text do
    cursor.mustBe <|
      s!"{alternatives (Holder.words.map (·.name))}, or the id of an opponent or the " ++
      "citation key of a source, such as \"smith2020\""
  pure (Holder.parse text)

/-! ## Values of closed lists -/

/-- The endorsement at a cursor. -/
private def endorse : Cursor → Decoded Endorse :=
  closed Endorse.parse (Endorse.all.map (·.name))

/-! ## Places -/

/-- The span at a cursor: a list of two numbers. -/
def Cursor.span (cursor : Cursor) : Decoded Span := do
  match cursor.value with
  | .arr #[first, second] =>
    match first.getNat?, second.getNat? with
    | .ok start, .ok stop => pure ⟨start, stop⟩
    | _, _ => cursor.mustBe "a span: a list of two whole numbers, such as [0, 5]"
  | _ => cursor.mustBe "a span: a list of two whole numbers, such as [0, 5]"

/-- The place at a cursor: an object with a paragraph and a span. -/
def Cursor.place (cursor : Cursor) : Decoded Place := do
  let fields ← cursor.object ["para", "span"]
  pure { para := ← (← fields.required "para").paraId, span := ← (← fields.required "span").span }

/-- The JSON form of a span. -/
def spanJson (span : Span) : Json := Json.arr #[span.start, span.stop]

/-- The JSON form of a place. -/
def placeJson (place : Place) : Json :=
  Json.mkObj [("para", place.para.toString), ("span", spanJson place.span)]

/-- What an answer points at, at a cursor: the id of a unit, or a place. -/
private def target (cursor : Cursor) : Decoded Target :=
  match cursor.value with
  | .str _ => Target.unit <$> cursor.id
  | .obj _ => Target.words <$> cursor.place
  | _ => cursor.mustBe "the id of a unit, or a place with the fields \"para\" and \"span\""

/-- The JSON form of what an answer points at. -/
private def targetJson : Target → Json
  | .unit id => id
  | .words place => placeJson place

/-! ## The record of a reader -/

/-- The record of a reader at a cursor. -/
def Cursor.readerRecord (cursor : Cursor) : Decoded Reader := do
  let fields ← cursor.object ["id", "role", "independence", "saw"]
  let seen ← (← (← fields.required "saw").array).mapM fun item => do
    pure (item, ← closed Seen.parse (Seen.all.map (·.name)) item)
  for (item, value) in seen, index in List.range seen.length do
    if (seen.take index).any (·.2 == value) then
      throw <| badRequest s!"The field \"{item.path}\" repeats \"{value.name}\"."
  pure {
    id := ← (← fields.required "id").reader
    role := ← closed Role.parse (Role.all.map (·.name)) (← fields.required "role")
    independence := ← closed Independence.parse (Independence.all.map (·.name))
      (← fields.required "independence")
    saw := seen.map (·.2) }

/-- The JSON form of the record of a reader. -/
def readerJson (reader : Reader) : Json :=
  Json.mkObj [("id", reader.id), ("role", reader.role.name),
    ("independence", reader.independence.name),
    ("saw", Json.arr (reader.saw.map fun item => (item.name : Json)).toArray)]

/-! ## Chains, units and the gist -/

/-- The chain at a cursor. -/
private def chain (cursor : Cursor) : Decoded Chain := do
  let fields ← cursor.object ["id", "label", "kind", "mentions"]
  pure {
    id := ← (← fields.required "id").id
    label := ← (← fields.required "label").string
    kind := ← closed ChainKind.parse (ChainKind.all.map (·.name)) (← fields.required "kind")
    mentions := ← (← (← fields.required "mentions").array).mapM (·.place) }

/-- The JSON form of a chain. -/
private def chainJson (chain : Chain) : Json :=
  Json.mkObj [("id", chain.id), ("label", chain.label), ("kind", chain.kind.name),
    ("mentions", Json.arr (chain.mentions.map placeJson).toArray)]

/-- The context at a cursor: `root`, or the id of the unit that opened the context. -/
private def context (cursor : Cursor) : Decoded Ctx := do
  let name ← cursor.string
  unless name == Ctx.rootName || isId name do
    cursor.mustBe "\"root\", or the id of the unit that opened the context"
  pure (Ctx.parse name)

/-- The unit at a cursor. A unit that reports a view has the endorsement of the author, and
no other unit has one. -/
private def textUnit (cursor : Cursor) : Decoded TextUnit := do
  let fields ← cursor.object ["id", "para", "span", "force", "holder", "ctx", "endorse", "props"]
  let force ← closed Force.parse (Force.all.map (·.name)) (← fields.required "force")
  let endorsement ← match fields.optional "endorse", force == .report with
    | some found, true => some <$> endorse found
    | none, false => pure none
    | none, true =>
      throw <| badRequest <|
        s!"The unit at \"{cursor.path}\" has the force \"report\", so it must have the " ++
        s!"field \"endorse\": {alternatives (Endorse.all.map (·.name))}."
    | some found, false =>
      throw <| badRequest <|
        s!"The field \"{found.path}\" is for a unit with the force \"report\" only."
  pure {
    id := ← (← fields.required "id").id
    place := { para := ← (← fields.required "para").paraId,
               span := ← (← fields.required "span").span }
    force
    holder := ← holder (← fields.required "holder")
    ctx := ← context (← fields.required "ctx")
    endorse := endorsement
    props := ← match fields.optional "props" with
      | some found => ids found
      | none => pure [] }

/-- The JSON form of a unit. -/
private def textUnitJson (unit : TextUnit) : Json :=
  Json.mkObj <|
    [("id", (unit.id : Json)), ("para", unit.place.para.toString), ("span", spanJson unit.place.span),
     ("force", unit.force.name), ("holder", unit.holder.name), ("ctx", unit.ctx.name)] ++
    (unit.endorse.map fun value => ("endorse", (value.name : Json))).toList ++
    (if unit.props.isEmpty then [] else
      [("props", Json.arr (unit.props.map Json.str).toArray)])

/-- An id at a cursor, or nothing for `null`. -/
private def optionalId (cursor : Cursor) : Decoded (Option String) :=
  if cursor.value == .null then pure none else some <$> cursor.id

/-- The JSON form of an id that can be absent. -/
private def optionalIdJson (id : Option String) : Json := (id.map Json.str).getD .null

/-- The gist at a cursor. -/
private def gist (cursor : Cursor) : Decoded Gist := do
  let fields ← cursor.object ["thesis", "supports", "unargued"]
  pure {
    thesis := ← optionalId (← fields.required "thesis")
    supports := ← ids (← fields.required "supports")
    unargued := ← ids (← fields.required "unargued") }

/-- The JSON form of a gist. -/
private def gistJson (gist : Gist) : Json :=
  Json.mkObj [("thesis", optionalIdJson gist.thesis),
    ("supports", Json.arr (gist.supports.map Json.str).toArray),
    ("unargued", Json.arr (gist.unargued.map Json.str).toArray)]

/-! ## Answers -/

/-- The names on the wire of the two forms of answer to a question. -/
def questionTypes : List String := ["open", "rhetorical"]

/-- The names on the wire of the ways in which a word refers. -/
def referentTypes : List String := ["chain", "bound", "expletive", "discourse", "generic"]

/-- The names on the wire of the ways in which a technical term has its sense. -/
def senseTypes : List String := ["defined", "background", "sense"]

/-- The names on the wire of what makes a noun phrase definite. -/
def definiteTypes : List String := ["unique", "bridging", "familiar"]

/-- The name on the wire of a delivery outside the text. -/
def outsideName : String := "outside"

/-- The value of the field `type` of the object at a cursor, with its place. -/
private def typeOf (cursor : Cursor) : Decoded (Cursor × String) := do
  let field ← (← cursor.anyObject).required "type"
  pure (field, ← field.string)

/-- The body of an answer to an obligation of a kind, at a cursor. The object can also have
the fields `more`: the alternatives of an answer, or the status of an alternative. -/
private def body (kind : Kind) (cursor : Cursor) (more : List String) : Decoded Body :=
  match kind with
  | .unit =>
    throw <| badRequest <|
      s!"The field \"{cursor.path}\" is an answer to an obligation of the kind UNIT. The " ++
      "units of the reading answer such an obligation: give them in the field \"units\"."
  | .ref => do
    let (field, type) ← typeOf cursor
    let known (names : List String) := cursor.object ("type" :: names ++ more)
    let cataphoric (fields : Fields) : Decoded Bool :=
      match fields.optional "cataphoric" with
      | some flag => flag.bool
      | none => pure false
    match type with
    | "chain" =>
      let fields ← known ["chain", "cataphoric"]
      pure (.reference (.chain (← (← fields.required "chain").id)) (← cataphoric fields))
    | "bound" =>
      let fields ← known ["ante", "cataphoric"]
      pure (.reference (.bound (← (← fields.required "ante").place)) (← cataphoric fields))
    | "discourse" =>
      let fields ← known ["range", "cataphoric"]
      pure (.reference (.discourse (← (← fields.required "range").place)) (← cataphoric fields))
    | "expletive" => do let _ ← known []; pure (.reference .expletive)
    | "generic" => do let _ ← known []; pure (.reference .generic)
    | _ => field.mustBe (alternatives referentTypes)
  | .conn => do
    let (field, type) ← typeOf cursor
    match Link.parse type with
    | some .inference =>
      let fields ← cursor.object (["type", "from", "to", "mode"] ++ more)
      pure (.inference (← ids (← fields.required "from")) (← (← fields.required "to").id)
        (← closed Mode.parse (Mode.all.map (·.name)) (← fields.required "mode")))
    | some .unrelated => do let _ ← cursor.object ("type" :: more); pure .unrelated
    | some link =>
      let fields ← cursor.object (["type", "from", "to"] ++ more)
      let source ← fields.required "from"
      let sides ← (← source.array).mapM target
      if sides.isEmpty then
        throw <| badRequest s!"The field \"{source.path}\" must name one unit or place at least."
      pure (.relation link sides (← target (← fields.required "to")))
    | none => field.mustBe (alternatives (Link.all.map (·.name)))
  | .attr => do
    let fields ← cursor.object (["holder", "extent", "endorse"] ++ more)
    pure (.attribution (← holder (← fields.required "holder"))
      (← (← fields.required "extent").place) (← endorse (← fields.required "endorse")))
  | .stance => do
    let fields ← cursor.object ("support" :: more)
    pure (.support (← ids (← fields.required "support")))
  | .quest => do
    let (field, type) ← typeOf cursor
    match type with
    | "open" =>
      let fields ← cursor.object (["type", "answer"] ++ more)
      pure (.question (← optionalId (← fields.required "answer")))
    | "rhetorical" =>
      let fields ← cursor.object (["type", "asserts"] ++ more)
      pure (.rhetorical (← (← fields.required "asserts").id))
    | _ => field.mustBe (alternatives questionTypes)
  | .prom => do
    let fields ← cursor.object (["gloss", "delivered"] ++ more)
    let delivered ← fields.required "delivered"
    let delivery ← match delivered.value with
      | .null => pure Delivery.missing
      | .str text =>
        if text == outsideName then pure Delivery.outside else Delivery.unit <$> delivered.id
      | _ => delivered.mustBe s!"the id of a unit, \"{outsideName}\" or null"
    pure (.promise (← (← fields.required "gloss").string) delivery)
  | .back => do
    let fields ← cursor.object ("target" :: more)
    let found ← fields.required "target"
    pure (.pointer (← if found.value == .null then pure none else some <$> target found))
  | .scope => do
    let fields ← cursor.object ("order" :: more)
    let order ← fields.required "order"
    let words ← (← order.array).mapM (·.nat)
    if words.length < 2 || words.eraseDups != words then
      throw <| badRequest <|
        s!"The field \"{order.path}\" must name two scope-bearing items or more by their " ++
        "first words, each one time."
    pure (.order words)
  | .modal => do
    let fields ← cursor.object ("modality" :: more)
    pure (.modality (← closed Modality.parse (Modality.all.map (·.name))
      (← fields.required "modality")))
  | .quant => do
    let fields ← cursor.object (["force", "domain"] ++ more)
    let domain ← fields.required "domain"
    let gloss := (← domain.string).trimAscii.toString
    if gloss.isEmpty then
      throw <| badRequest <|
        s!"The field \"{domain.path}\" must say in some words which things the word speaks of."
    pure (.quantity (← closed Quantity.parse (Quantity.all.map (·.name))
      (← fields.required "force")) gloss)
  | .negc => do
    let fields ← cursor.object ("claim" :: more)
    pure (.denial (← optionalId (← fields.required "claim")))
  | .definite => do
    let (field, type) ← typeOf cursor
    match type with
    | "unique" => do let _ ← cursor.object ("type" :: more); pure (.definite .unique)
    | "bridging" =>
      let fields ← cursor.object (["type", "anchor"] ++ more)
      pure (.definite (.bridging (← (← fields.required "anchor").place)))
    | "familiar" => do let _ ← cursor.object ("type" :: more); pure (.definite .familiar)
    | _ => field.mustBe (alternatives definiteTypes)
  | .cmp => do
    let fields ← cursor.object ("standard" :: more)
    let standard ← fields.required "standard"
    match standard.value with
    | .str text =>
      let gloss := text.trimAscii.toString
      if gloss.isEmpty then
        throw <| badRequest <|
          s!"The field \"{standard.path}\" must say in some words what the comparison is " ++
          "with, or it must be the place of the words that say it."
      pure (.compared (.gloss gloss))
    | _ => pure (.compared (.words (← standard.place)))
  | .ex => do
    let fields ← cursor.object ("general" :: more)
    pure (.instanceOf (← optionalId (← fields.required "general")))
  | .quote => do
    let fields ← cursor.object ("source" :: more)
    let source ← fields.required "source"
    if source.value == .null then pure (.quoted none) else
      let key ← source.string
      unless isCitationKey key do
        source.mustBe "the citation key of a source, such as \"smith2020\", or null"
      pure (.quoted (some key))
  | .cite => do
    let fields ← cursor.object ("claim" :: more)
    pure (.cited (← optionalId (← fields.required "claim")))
  | .range => do
    let fields ← cursor.object ("scale" :: more)
    let scale ← fields.required "scale"
    if scale.value == .null then pure (.range none) else
      let gloss := (← scale.string).trimAscii.toString
      if gloss.isEmpty then
        throw <| badRequest <|
          s!"The field \"{scale.path}\" must say in some words which scale joins the two " ++
          "ends of the range, or it must be null."
      pure (.range (some gloss))
  | .term => do
    let (field, type) ← typeOf cursor
    match type with
    | "defined" =>
      let fields ← cursor.object (["type", "unit"] ++ more)
      pure (.defined (← (← fields.required "unit").id))
    | "background" => do let _ ← cursor.object ("type" :: more); pure .background
    | "sense" =>
      let fields ← cursor.object (["type", "sense"] ++ more)
      pure (.sense (← (← fields.required "sense").senseId))
    | _ => field.mustBe (alternatives senseTypes)

/-- The fields of the JSON form of the body of an answer. -/
private def bodyFields : Body → List (String × Json)
  | .reference referent cataphoric =>
    [("type", (referent.name : Json))] ++
    (match referent with
     | .chain id => [("chain", (id : Json))]
     | .bound ante => [("ante", placeJson ante)]
     | .discourse words => [("range", placeJson words)]
     | .expletive | .generic => []) ++
    (if cataphoric then [("cataphoric", (true : Json))] else [])
  | .inference premises conclusion mode =>
    [("type", (Link.inference.name : Json)),
     ("from", Json.arr (premises.map Json.str).toArray), ("to", conclusion),
     ("mode", mode.name)]
  | .relation link source to =>
    [("type", (link.name : Json)), ("from", Json.arr (source.map targetJson).toArray),
     ("to", targetJson to)]
  | .unrelated => [("type", (Link.unrelated.name : Json))]
  | .attribution who extent endorsement =>
    [("holder", (who.name : Json)), ("extent", placeJson extent), ("endorse", endorsement.name)]
  | .support units => [("support", Json.arr (units.map Json.str).toArray)]
  | .question answer => [("type", ("open" : Json)), ("answer", optionalIdJson answer)]
  | .rhetorical asserts => [("type", ("rhetorical" : Json)), ("asserts", asserts)]
  | .promise gloss delivered =>
    [("gloss", (gloss : Json)),
     ("delivered", match delivered with
       | .unit id => (id : Json)
       | .outside => outsideName
       | .missing => .null)]
  | .pointer found => [("target", (found.map targetJson).getD .null)]
  | .order words => [("order", Json.arr (words.map fun (word : Nat) => (word : Json)).toArray)]
  | .modality which => [("modality", (which.name : Json))]
  | .quantity force domain => [("force", (force.name : Json)), ("domain", domain)]
  | .denial claim => [("claim", optionalIdJson claim)]
  | .defined unit => [("type", ("defined" : Json)), ("unit", unit)]
  | .background => [("type", ("background" : Json))]
  | .sense id => [("type", ("sense" : Json)), ("sense", id)]
  | .definite how =>
    ("type", (how.name : Json)) ::
      (match how with
       | .bridging anchor => [("anchor", placeJson anchor)]
       | .unique | .familiar => [])
  | .compared (.words place) => [("standard", placeJson place)]
  | .compared (.gloss text) => [("standard", text)]
  | .instanceOf general => [("general", (general.map Json.str).getD .null)]
  | .quoted source => [("source", optionalIdJson source)]
  | .cited claim => [("claim", optionalIdJson claim)]
  | .range scale => [("scale", (scale.map Json.str).getD .null)]

/-- The answer to an obligation of a kind, at a cursor: a reason for no answer, or a body
with its alternatives. -/
private def answer (kind : Kind) (cursor : Cursor) : Decoded Answer := do
  let fields ← cursor.anyObject
  match fields.optional "na" with
  | some reason =>
    let _ ← cursor.object ["na"]
    let names := kind.naReasons.map (·.name)
    match (NaReason.parse (← reason.string)).filter kind.naReasons.contains with
    | some found => pure (.na found)
    | none =>
      if names.isEmpty then
        throw <| badRequest <|
          s!"The field \"{reason.path}\" gives a reason for no answer, and an obligation of " ++
          s!"the kind {kind.name} has no such reason."
      else reason.mustBe (alternatives names)
  | none =>
    let alts ← match fields.optional "alts" with
      | none => pure []
      | some list => (← list.array).mapM fun item => do
          let found ← body kind item ["status", "why"]
          let extra ← item.anyObject
          pure {
            body := found
            status := ← closed Status.parse (Status.all.map (·.name)) (← extra.required "status")
            why := ← match extra.optional "why" with
              | some why => why.string
              | none => pure "" : Alt }
    pure (.given (← body kind cursor ["alts"]) alts)

/-- The JSON form of an answer. -/
private def answerJson : Answer → Json
  | .na reason => Json.mkObj [("na", reason.name)]
  | .given found alts =>
    Json.mkObj <| bodyFields found ++
      (if alts.isEmpty then [] else
        [("alts", Json.arr (alts.map fun alt => Json.mkObj <|
          bodyFields alt.body ++ [("status", (alt.status.name : Json))] ++
          (if alt.why.isEmpty then [] else [("why", (alt.why : Json))])).toArray)])

/-- What the id of an obligation with an answer must be, for a message. -/
def answerKeyRule : String :=
  "the id of an obligation, such as \"O:p01:REF:21\""

/-- The answers in the object at a cursor, in the order of the obligations. -/
private def answers (cursor : Cursor) : Decoded (List (Key × Answer)) := do
  let fields ← cursor.anyObject
  let found ← fields.fields.toList.mapM fun (name, _) => do
    let some key := Key.parse name
      | throw <| badRequest <|
          s!"The field \"{cursor.path}\" has the name \"{name}\", which is not {answerKeyRule}."
    pure (key, ← answer key.kind (← fields.required name))
  pure (sortBy (fun first second => first.1.isBefore second.1) found)

/-! ## The argument map -/

/-- The propositions in the object at a cursor: for the id of a proposition, its gloss and
its kind. A proposition with no kind is a claim. -/
private def propositions (cursor : Cursor) : Decoded (List Arg.Proposition) := do
  let fields ← cursor.anyObject
  fields.fields.toList.mapM fun (name, _) => do
    unless isId name do
      throw <| badRequest <|
        s!"The field \"{cursor.path}\" has the name \"{name}\", which is not {idRule}."
    let own ← (← fields.required name).object ["gloss", "kind"]
    let glossCursor ← own.required "gloss"
    let gloss := (← glossCursor.string).trimAscii.toString
    if gloss.isEmpty then
      throw <| badRequest <|
        s!"The field \"{glossCursor.path}\" must say in some words what the proposition says."
    pure {
      id := name, gloss
      kind := ← match own.optional "kind" with
        | some found => closed Arg.PropKind.parse (Arg.PropKind.all.map (·.name)) found
        | none => pure .claim }

/-- The slots of the premises of a step at a cursor: for the id of a premise, the name of
the slot that it fills. -/
private def slots (cursor : Cursor) : Decoded (List (String × Arg.Slot)) := do
  let fields ← cursor.anyObject
  fields.fields.toList.mapM fun (name, _) => do
    unless isId name do
      throw <| badRequest <|
        s!"The field \"{cursor.path}\" has the name \"{name}\", which is not {idRule}."
    let slot ← closed Arg.Slot.parse (Arg.Slot.all.map (·.name)) (← fields.required name)
    pure (name, slot)

/-- The numbers of some critical questions at a cursor. The first question of a scheme has
the number 1. -/
private def questions (cursor : Cursor) : Decoded (List Nat) := do
  (← cursor.array).mapM fun item => do
    let number ← item.nat
    if number == 0 then
      item.mustBe "the number of a critical question: the first question has the number 1"
    pure number

/-- The step at a cursor. The field `marker` is necessary: the id of an obligation of the
kind `CONN`, or `null` for a step that the text does not signal. A step can have a scheme,
the slot of the scheme that each premise fills, and the critical questions of the scheme
that the reader raises. -/
private def step (cursor : Cursor) : Decoded Arg.Step := do
  let fields ← cursor.object
    ["id", "prems", "concl", "mode", "marker", "ctx", "scheme", "slots", "raised"]
  let markerCursor ← fields.required "marker"
  let markerRule := "the id of an obligation of the kind CONN, such as \"O:p01:CONN:6\", or null"
  let marker ← match markerCursor.value with
    | .null => pure none
    | .str text =>
      match (Key.parse text).filter (·.kind == .conn) with
      | some key => pure (some key)
      | none => markerCursor.mustBe markerRule
    | _ => markerCursor.mustBe markerRule
  pure {
    id := ← (← fields.required "id").id
    prems := ← ids (← fields.required "prems")
    concl := ← (← fields.required "concl").id
    mode := ← closed Mode.parse (Mode.all.map (·.name)) (← fields.required "mode")
    marker
    ctx := ← context (← fields.required "ctx")
    scheme := ← (fields.optional "scheme").mapM
      (closed Arg.Scheme.parse (Arg.Scheme.all.map (·.name)))
    slots := ← match fields.optional "slots" with
      | some found => slots found
      | none => pure []
    raised := ← match fields.optional "raised" with
      | some found => questions found
      | none => pure [] }

/-- The attack at a cursor. -/
private def attack (cursor : Cursor) : Decoded Arg.Attack := do
  let fields ← cursor.object ["id", "src", "tgt", "how", "on"]
  pure {
    id := ← (← fields.required "id").id
    src := ← (← fields.required "src").id
    tgt := ← (← fields.required "tgt").id
    how := ← closed Arg.How.parse (Arg.How.all.map (·.name)) (← fields.required "how")
    on := ← (fields.optional "on").mapM (·.id) }

/-- The argument map at a cursor: each section that the object has. -/
private def argMap (cursor : Cursor) : Decoded Arg.ArgMap := do
  let fields ← cursor.object ["props", "steps", "attacks", "thesis"]
  pure {
    props := ← match fields.optional "props" with
      | some found => propositions found
      | none => pure []
    steps := ← match fields.optional "steps" with
      | some found => do (← found.array).mapM step
      | none => pure []
    attacks := ← match fields.optional "attacks" with
      | some found => do (← found.array).mapM attack
      | none => pure []
    thesis := ← (fields.optional "thesis").mapM (·.id) }

/-- The JSON form of an argument map. A map with no thesis has no field `thesis`, a step
with no scheme has no field `scheme`, and a step with no slot or with no critical question
has no field for it. -/
private def argMapJson (map : Arg.ArgMap) : Json :=
  Json.mkObj <|
    [("props", Json.mkObj (map.props.map fun prop =>
       (prop.id, Json.mkObj [("gloss", (prop.gloss : Json)), ("kind", prop.kind.name)]))),
     ("steps", Json.arr (map.steps.map fun step => Json.mkObj <|
       [("id", (step.id : Json)), ("prems", Json.arr (step.prems.map Json.str).toArray),
        ("concl", step.concl), ("mode", step.mode.name),
        ("marker", (step.marker.map fun key => (key.toString : Json)).getD .null),
        ("ctx", step.ctx.name)] ++
       (step.scheme.map fun scheme => ("scheme", (scheme.name : Json))).toList ++
       (if step.slots.isEmpty then [] else
         [("slots", Json.mkObj (step.slots.map fun (prop, slot) =>
            (prop, (slot.name : Json))))]) ++
       (if step.raised.isEmpty then [] else
         [("raised", Json.arr (step.raised.map fun (number : Nat) =>
            (number : Json)).toArray)])).toArray),
     ("attacks", Json.arr (map.attacks.map fun attack => Json.mkObj <|
       [("id", (attack.id : Json)), ("src", attack.src), ("tgt", attack.tgt),
        ("how", attack.how.name)] ++
       (attack.on.map fun id => ("on", (id : Json))).toList).toArray)] ++
    (map.thesis.map fun id => ("thesis", (id : Json))).toList

/-! ## The forms -/

/-- What the symbol of a signature must be, for a message. -/
def symbolRule : String :=
  "a letter of ASCII, and then letters of ASCII, digits and the character \"_\", and no " ++
  "word of the language of the forms"

/-- The symbols in the object at a cursor, each with the fields `known` of its declaration:
the name of the symbol, and the cursor and the fields of its object. -/
private def symbols (cursor : Cursor) (known : List String) :
    Decoded (List (String × Cursor × Fields)) := do
  let fields ← cursor.anyObject
  fields.fields.toList.mapM fun (name, _) => do
    unless Logic.isName name do
      throw <| badRequest <|
        s!"The field \"{cursor.path}\" has the name \"{name}\", which is not {symbolRule}."
    let own ← fields.required name
    pure (name, own, ← own.object known)

/-- The words in the field `name` of the declaration of a symbol: a template or a name in
English. -/
private def wordsOf (fields : Fields) (name : String) : Decoded String := do
  let cursor ← fields.required name
  let say := (← cursor.string).trimAscii.toString
  if say.isEmpty then
    throw <| badRequest s!"The field \"{cursor.path}\" must say the symbol in some words."
  pure say

/-- The words in the field `say` of the declaration of a symbol. -/
private def sayOf (fields : Fields) : Decoded String := wordsOf fields "say"

/-- The signature at a cursor. -/
private def signature (cursor : Cursor) : Decoded Logic.Signature := do
  let fields ← cursor.object ["preds", "consts", "modals"]
  let preds ← match fields.optional "preds" with
    | none => pure []
    | some found => (← symbols found ["arity", "say"]).mapM fun (name, _, own) => do
        pure ({ name, arity := ← (← own.required "arity").nat, say := ← sayOf own } : Logic.Pred)
  let consts ← match fields.optional "consts" with
    | none => pure []
    | some found => (← symbols found ["say"]).mapM fun (name, _, own) => do
        pure ({ name, say := ← sayOf own } : Logic.Const)
  let modals ← match fields.optional "modals" with
    | none => pure []
    | some found => (← symbols found ["frame", "box", "dia"]).mapM fun (name, _, own) => do
        let frame ← closed Logic.Frame.parse (Logic.Frame.all.map (·.name))
          (← own.required "frame")
        pure ({ name, frame, box := ← wordsOf own "box", dia := ← wordsOf own "dia" } :
          Logic.Modality)
  pure { preds, consts, modals }

/-- The liberty at a cursor: the name of a liberty, or an object with the note of the
liberty `other`. -/
private def liberty (cursor : Cursor) : Decoded Liberty := do
  let names := Liberty.plain.map (·.name)
  let rule := alternatives names ++ ", or an object with the field \"other\" and a note"
  match cursor.value with
  | .str name =>
    match Liberty.parse name with
    | some found => pure found
    | none => cursor.mustBe rule
  | .obj _ =>
    let noteCursor ← (← cursor.object [Liberty.otherName]).required Liberty.otherName
    let note := (← noteCursor.string).trimAscii.toString
    if note.isEmpty then
      throw <| badRequest <|
        s!"The field \"{noteCursor.path}\" must say in some words which liberty the form takes."
    pure (.other note)
  | _ => cursor.mustBe rule

/-- The entry of a lexical map at a cursor: a symbol with its words, or a symbol that is
implicit. -/
private def lexEntry (cursor : Cursor) : Decoded LexEntry := do
  let fields ← cursor.object ["sym", "para", "span", "implicit"]
  let symCursor ← fields.required "sym"
  let sym ← symCursor.string
  unless Logic.isName sym do symCursor.mustBe symbolRule
  match fields.optional "implicit" with
  | some flag =>
    unless ← flag.bool do
      throw <| badRequest <|
        s!"The field \"{flag.path}\" must be true: a symbol with words in the text has the " ++
        "fields \"para\" and \"span\"."
    if (fields.optional "para").isSome || (fields.optional "span").isSome then
      throw <| badRequest <|
        s!"The value at \"{cursor.path}\" is implicit, so it has no words: it must not " ++
        "have the fields \"para\" and \"span\"."
    pure { sym, place := none }
  | none =>
    pure { sym
           place := some { para := ← (← fields.required "para").paraId
                           span := ← (← fields.required "span").span } }

/-- The text of a form at a cursor: some characters that are not only spaces. -/
private def formText (cursor : Cursor) : Decoded String := do
  let text := (← cursor.string).trimAscii.toString
  if text.isEmpty then
    throw <| badRequest s!"The field \"{cursor.path}\" must be the text of a form."
  pure text

/-- The form of the proposition `prop` at a cursor. A proposition with no form has a reason,
and no other field. -/
private def propForm (prop : String) (cursor : Cursor) : Decoded PropForm := do
  let fields ← cursor.object ["form", "reason", "alts", "liberties", "lex"]
  let formCursor ← fields.required "form"
  if formCursor.value == .null then
    let _ ← cursor.object ["form", "reason"]
    let reasonCursor ← fields.required "reason"
    let reason := (← reasonCursor.string).trimAscii.toString
    if reason.isEmpty then
      throw <| badRequest <|
        s!"The field \"{reasonCursor.path}\" must say in some words why the proposition has " ++
        "no form."
    pure { prop, text := none, reason }
  else
    if let some reason := fields.optional "reason" then
      throw <| badRequest <|
        s!"The field \"{reason.path}\" is for a proposition with no form: a proposition " ++
        "with a form has no such field."
    let alts ← match fields.optional "alts" with
      | none => pure []
      | some list => (← list.array).mapM fun item => do
          let own ← item.object ["form", "status", "why"]
          pure ({
            text := ← formText (← own.required "form")
            status := ← closed Status.parse (Status.all.map (·.name)) (← own.required "status")
            why := ← match own.optional "why" with
              | some why => why.string
              | none => pure "" } : FormAlt)
    let liberties ← match fields.optional "liberties" with
      | none => pure []
      | some list => (← list.array).mapM liberty
    let lex ← match fields.optional "lex" with
      | none => pure []
      | some list => (← list.array).mapM lexEntry
    pure { prop, text := some (← formText formCursor), alts, liberties, lex }

/-- Layer L6 at a cursor: the signature, the forms of the propositions, and the bridge
premises of the steps. -/
private def formsOf (cursor : Cursor) : Decoded Forms := do
  let fields ← cursor.object ["sig", "props", "bridges"]
  let sig ← match fields.optional "sig" with
    | some found => signature found
    | none => pure {}
  let named {α : Type} (name : String) (read : String → Cursor → Decoded α) :
      Decoded (List α) :=
    match fields.optional name with
    | none => pure []
    | some found => do
      let own ← found.anyObject
      own.fields.toList.mapM fun (id, _) => do
        unless isId id do
          throw <| badRequest <|
            s!"The field \"{found.path}\" has the name \"{id}\", which is not {idRule}."
        read id (← own.required id)
  let props ← named "props" propForm
  let bridges ← named "bridges" fun step list => do
    pure (step, ← (← list.array).mapM formText)
  pure { sig, props, bridges }

/-- The JSON form of a liberty: its name, or an object with the note of the liberty
`other`. -/
def libertyJson : Liberty → Json
  | .other note => Json.mkObj [(Liberty.otherName, (note : Json))]
  | plain => (plain.name : Json)

/-- The JSON form of the form of a proposition. A form with no alternative, no liberty or no
entry of the lexical map has no field for it. -/
private def propFormJson (form : PropForm) : Json :=
  match form.text with
  | none => Json.mkObj [("form", .null), ("reason", form.reason)]
  | some text =>
    Json.mkObj <|
      [("form", (text : Json))] ++
      (if form.alts.isEmpty then [] else
        [("alts", Json.arr (form.alts.map fun alt => Json.mkObj <|
           [("form", (alt.text : Json)), ("status", alt.status.name)] ++
           (if alt.why.isEmpty then [] else [("why", (alt.why : Json))])).toArray)]) ++
      (if form.liberties.isEmpty then [] else
        [("liberties", Json.arr (form.liberties.map libertyJson).toArray)]) ++
      (if form.lex.isEmpty then [] else
        [("lex", Json.arr (form.lex.map fun entry => match entry.place with
           | some place =>
             Json.mkObj [("sym", (entry.sym : Json)), ("para", place.para.toString),
                         ("span", spanJson place.span)]
           | none => Json.mkObj [("sym", (entry.sym : Json)), ("implicit", true)]).toArray)])

/-- The JSON form of layer L6. A signature with no modality has no field for them, and a
layer with no bridge premise has no field for them. -/
private def formsJson (forms : Forms) : Json :=
  Json.mkObj <|
    [("sig", Json.mkObj <|
       [("preds", Json.mkObj (forms.sig.preds.map fun pred =>
          (pred.name, Json.mkObj [("arity", (pred.arity : Json)), ("say", pred.say)]))),
        ("consts", Json.mkObj (forms.sig.consts.map fun const =>
          (const.name, Json.mkObj [("say", (const.say : Json))])))] ++
       (if forms.sig.modals.isEmpty then [] else
         [("modals", Json.mkObj (forms.sig.modals.map fun modality =>
            (modality.name, Json.mkObj [("frame", (modality.frame.name : Json)),
              ("box", modality.box), ("dia", modality.dia)])))])),
     ("props", Json.mkObj (forms.props.map fun form => (form.prop, propFormJson form)))] ++
    (if forms.bridges.isEmpty then [] else
      [("bridges", Json.mkObj (forms.bridges.map fun (step, texts) =>
        (step, Json.arr (texts.map fun (text : String) => (text : Json)).toArray)))])

/-! ## The reviews -/

/-- The reviews at a cursor: for the name of a reader and the id of a proposition, the form
in words that the reviewer read, the answer and a note. -/
private def reviewsOf (cursor : Cursor) : Decoded (List Review) := do
  let readers ← cursor.readerValues
  let each ← readers.mapM fun (reader, found) => do
    let own ← found.anyObject
    own.fields.toList.mapM fun (prop, _) => do
      unless isId prop do
        throw <| badRequest <|
          s!"The field \"{found.path}\" has the name \"{prop}\", which is not {idRule}."
      let fields ← (← own.required prop).object ["say", "answer", "note"]
      let sayCursor ← fields.required "say"
      let say := (← sayCursor.string).trimAscii.toString
      if say.isEmpty then
        throw <| badRequest <|
          s!"The field \"{sayCursor.path}\" must have the form in words that the reviewer read."
      pure ({
        reader, prop, say
        answer := ← closed ReviewAnswer.parse (ReviewAnswer.all.map (·.name))
          (← fields.required "answer")
        note := ← match fields.optional "note" with
          | some note => do pure (← note.string).trimAscii.toString
          | none => pure "" } : Review)
  pure each.flatten

/-- The JSON form of the reviews of a reading: by the reader, and then by the proposition. A
review with no note has no field for it. -/
private def reviewsJson (reviews : List Review) : Json :=
  Json.mkObj <| (reviews.map (·.reader)).eraseDups.map fun reader =>
    (reader, Json.mkObj ((reviews.filter (·.reader == reader)).map fun review =>
      (review.prop, Json.mkObj <|
        [("say", (review.say : Json)), ("answer", (review.answer.name : Json))] ++
        (if review.note.isEmpty then [] else [("note", (review.note : Json))]))))

/-! ## A reading -/

/-- The fields of a reading: the record of the reader and the sections. -/
def readingFields : List String :=
  ["reader", "chains", "units", "answers", "map", "forms", "gist", "reviews"]

/-- The reading in the fields of an object: the record of the reader, and each section that
the object has. -/
def Fields.reading (fields : Fields) : Decoded Reading := do
  pure {
    reader := ← (← fields.required "reader").readerRecord
    chains := ← match fields.optional "chains" with
      | some found => do (← found.array).mapM chain
      | none => pure []
    units := ← match fields.optional "units" with
      | some found => do (← found.array).mapM textUnit
      | none => pure []
    answers := ← match fields.optional "answers" with
      | some found => answers found
      | none => pure []
    map := ← match fields.optional "map" with
      | some found => argMap found
      | none => pure {}
    forms := ← match fields.optional "forms" with
      | some found => formsOf found
      | none => pure {}
    gist := ← (fields.optional "gist").mapM gist
    reviews := ← match fields.optional "reviews" with
      | some found => reviewsOf found
      | none => pure [] }

/-- The fields of the JSON form of a reading. A reading with no gist has no field `gist`,
a reading with an empty map has no field `map`, a reading with no symbol and no form has no
field `forms`, and a reading with no review has no field `reviews`. -/
def readingJson (reading : Reading) : List (String × Json) :=
  [("reader", readerJson reading.reader),
   ("chains", Json.arr (reading.chains.map chainJson).toArray),
   ("units", Json.arr (reading.units.map textUnitJson).toArray),
   ("answers", Json.mkObj (reading.answers.map fun (key, found) =>
      (key.toString, answerJson found)))] ++
  (if reading.map.isEmpty then [] else [("map", argMapJson reading.map)]) ++
  (if reading.forms.isEmpty then [] else [("forms", formsJson reading.forms)]) ++
  (reading.gist.map fun found => ("gist", gistJson found)).toList ++
  (if reading.reviews.isEmpty then [] else [("reviews", reviewsJson reading.reviews)])

/-! ## A stored reading -/

/-- The fields of the record of a stored reading. -/
def storedFields : List String := ["schema", "paras"] ++ readingFields

/-- Is `text` a SHA-256 in lower-case hexadecimal: 64 digits? -/
def isSha256 (text : String) : Bool :=
  text.length == 64 && text.toList.all fun c => c.isDigit || ('a' ≤ c && c ≤ 'f')

/-- The stamps in the object at a cursor: the id of a paragraph, and the SHA-256 of its text.
The stamps are in the order of the numbers of the paragraphs, as the executable makes them. -/
def Cursor.stamps (cursor : Cursor) : Decoded (List (ParaId × String)) := do
  let fields ← cursor.anyObject
  let found ← fields.fields.toList.mapM fun (name, _) => do
    let some para := ParaId.parse name
      | throw <| badRequest <|
          s!"The field \"{cursor.path}\" has the name \"{name}\", which is not a paragraph " ++
          "id such as \"p01\"."
    let found ← fields.required name
    let sha ← found.string
    unless isSha256 sha do
      found.mustBe "a SHA-256: 64 hexadecimal digits in lower case"
    pure (para, sha)
  pure (sortBy (fun first second => first.1.number < second.1.number) found)

/-- The stored reading in the record at a cursor. The record has each section, and the gist
if the reader gave one. -/
def Cursor.stored (cursor : Cursor) : Decoded Stored := do
  let fields ← cursor.object storedFields
  let schema ← fields.required "schema"
  unless (← schema.string) == schemaId do
    schema.mustBe s!"\"{schemaId}\""
  for name in ["chains", "units", "answers"] do
    if (fields.optional name).isNone then
      throw <| badRequest s!"The record at \"{cursor.path}\" has no section \"{name}\"."
  pure { reading := ← fields.reading, stamps := ← (← fields.required "paras").stamps }

/-- The stamp of a paragraph of a document with the blocks `blocks`: the SHA-256 of its text.
A paragraph that the document does not have has no stamp. -/
def stampOf (blocks : List Block) (para : ParaId) : Option String :=
  (blocks.find? (·.id == para)).map fun block => sha256Chars block.text

/-- The stored readings in the field `readings` of a request: for the name of a reader, the
record of its reading. The readings are in the order of the names. A request with no such
field has no reading. -/
def Fields.readings (fields : Fields) : Decoded (List Stored) :=
  match fields.optional "readings" with
  | none => pure []
  | some cursor => do
    (← cursor.readerValues).mapM fun (name, found) => do
      let stored ← found.stored
      unless stored.reading.reader.id == name do
        throw ⟨"other-reader",
          s!"The record at \"{found.path}\" is the reading of the reader " ++
          s!"\"{stored.reading.reader.id}\". The name of a reading is the name of its reader."⟩
      pure stored

/-- The records of the readers in the field `readers` of a request: for the name of a reader,
its record. The records are in the order of the names. A request with no such field has no
record. The MCP server takes the record of a reader from its stored reading, so a subcommand
that must not read a reading can know the readers of a version. -/
def Fields.readers (fields : Fields) : Decoded (List Reader) :=
  match fields.optional "readers" with
  | none => pure []
  | some cursor => do
    (← cursor.readerValues).mapM fun (name, found) => do
      let record ← found.readerRecord
      unless record.id == name do
        throw ⟨"other-reader",
          s!"The record at \"{found.path}\" is the record of the reader \"{record.id}\". " ++
          "The name of a record is the name of its reader."⟩
      pure record

/-- The readings of a version for the checks: the current part of each stored reading for a
document with the blocks `blocks`, and the paragraphs that are stale for it. -/
def currentReadings (blocks : List Block) (stored : List Stored) :
    List (Reading × List ParaId) :=
  stored.map (·.current (stampOf blocks))

/-- The reading of the reader that a cursor names, for a subcommand that reads the reading of
one reader: the current part of the stored reading, and the paragraphs that are stale for
it. `current` has the readings of the version. A version can have no reading of the reader,
and a reading with a fault of its form takes no part in a check. -/
def Cursor.readingOf (cursor : Cursor) (blocks : List Block)
    (current : List (Reading × List ParaId)) : Decoded (Reading × List ParaId) := do
  let reader ← cursor.reader
  match current.find? (·.1.reader.id == reader) with
  | some found =>
    unless (validate blocks found.1).isEmpty do
      throw ⟨"bad-reading",
        s!"The reading of the reader \"{reader}\" has a fault of its form. Call report " ++
        "for its findings, and send the reading again with reading_put."⟩
    pure found
  | none =>
    let names := current.map (·.1.reader.id)
    throw ⟨"unknown-reader",
      s!"There is no reading of the reader \"{reader}\". " ++
      (if names.isEmpty then "No reader has a reading."
       else s!"The readers with a reading are: {", ".intercalate names}.")⟩

/-- The first fields of the record of a layer with stamps: the schema id, and the stamp of
each paragraph in the field `paras`. -/
def stampFields (stamps : List (ParaId × String)) : List (String × Json) :=
  [("schema", (schemaId : Json)),
   ("paras", Json.mkObj (stamps.map fun (para, sha) => (para.toString, (sha : Json))))]

/-- The record of a stored reading. -/
def storedJson (stored : Stored) : Json :=
  Json.mkObj (stampFields stored.stamps ++ readingJson stored.reading)

end Baroco.Wire
