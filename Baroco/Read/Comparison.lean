import Baroco.Read.Diff
import Baroco.Read.Intent

/-!
# A comparison: two readings, or the intent sheet and a reading

A comparison has two sides. Each side says something about the same things:
the answer to an obligation, the force and the holder of some words, the
thesis. An item of a comparison is one such thing, with what each side says
about it as text, and with the parts in which the two sides differ.

The comparison of two readings has an item for each obligation that the two
readers answer and that has a rule of agreement, for each pair of aligned
units, and for the thesis (`Baroco/Read/Diff.lean` has the rules). An
obligation with a live alternative is an item too.

The comparison of the intent sheet with a reading shows where the text does
not say to a reader what the author wants it to say:

* the thesis: the words that the sheet names, and the thesis unit of the
  reader;
* a referent: the words that the sheet names as the antecedent, and the
  answer of the reader to the obligation;
* a claim with a place: the author holds each claim of the sheet. So the unit
  of the reader that aligns with the place is no supposition, no question
  and no quotation; if it reports a view, the author endorses the view; and
  if not, its holder is the author;
* an opponent: in a paragraph that gives the view of the opponent, one unit
  of the reader at least has another holder than the author.

The comparison does not read the support of a claim or the terms of a sheet:
a reading has the steps of an argument and the senses of terms from a later
layer.
-/

namespace Baroco.Read

open Baroco.Source
open Baroco.Oblig
open Baroco.Report

/-- The name of the kind of the item about the thesis. -/
def thesisKind : String := "THESIS"

/-- One thing that the two sides of a comparison speak about. -/
structure Item where
  /-- The kind of the item: the name of a kind of obligation, or `THESIS`. -/
  kind : String
  /-- The words of the text that the item is about, if it is about words. -/
  place : Option Place
  /-- The name of the thing in a sentence, such as `the answer to O:p01:REF:21`. -/
  topic : String
  /-- What the first side says, if it says something. -/
  first : Option String
  /-- What the second side says, if it says something. -/
  second : Option String
  /-- The parts in which the two sides differ, by name: no part if they agree. There is no
  result if a side says nothing, or if no rule compares what the sides say. -/
  differ : Option (List String)
  /-- The live alternatives of the first side. -/
  firstAlts : List String := []
  /-- The live alternatives of the second side. -/
  secondAlts : List String := []
  deriving DecidableEq, Repr

namespace Item

/-- Does a rule compare what the two sides say? -/
def isCompared (item : Item) : Bool := item.differ.isSome

/-- Do the two sides agree? -/
def agrees (item : Item) : Bool := item.differ == some []

/-- Has a side a live alternative? -/
def isOpen (item : Item) : Bool := !item.firstAlts.isEmpty || !item.secondAlts.isEmpty

/-- Is the item contested: do the sides differ, or has a side a live alternative? -/
def isContested (item : Item) : Bool := (item.isCompared && !item.agrees) || item.isOpen

end Item

/-- A comparison of two sides. -/
structure Comparison where
  /-- The name of the first side: the name of a reader, or `intent`. -/
  first : String
  /-- The name of the second side: the name of a reader. -/
  second : String
  /-- The items, in the order of the kinds of things: answers, units, thesis. -/
  items : List Item
  /-- The number of units of the first side with no aligned unit of the second side: for
  the intent sheet, the claims with a place. -/
  firstOnly : Nat := 0
  /-- The number of units of the second side with no aligned unit of the first side. -/
  secondOnly : Nat := 0
  deriving DecidableEq, Repr

/-- The kinds of the items of a comparison, in the order of a result. -/
def itemKinds : List String := (Kind.all.filter hasRule).map (·.name) ++ [Kind.unit.name, thesisKind]

/-- The agreement of the two sides for each kind: the kind, the number of items that a rule
compares, and the number of them in which the sides agree. -/
def Comparison.rates (comparison : Comparison) : List (String × Nat × Nat) :=
  itemKinds.map fun kind =>
    let ofKind := comparison.items.filter fun item => item.kind == kind && item.isCompared
    (kind, ofKind.length, (ofKind.filter (·.agrees)).length)

/-- The contested items of a comparison. -/
def Comparison.contested (comparison : Comparison) : List Item :=
  comparison.items.filter (·.isContested)

/-- The comparison with the items of the kinds `kinds` only. -/
def Comparison.ofKinds (comparison : Comparison) (kinds : List String) : Comparison :=
  { comparison with items := comparison.items.filter fun item => kinds.contains item.kind }

/-! ## The findings of a comparison -/

/-- The name of a side in a sentence: `the intent sheet`, or `the reader b1`. `atStart` gives
the name a capital letter. -/
private def sideName (name : String) (atStart : Bool := false) : String :=
  let article := if atStart then "The" else "the"
  if name == sheetName then s!"{article} intent sheet" else s!"{article} reader {name}"

/-- The repair of a finding of a comparison, by the order of the triage: the reading first,
and then the text. -/
private def repairOf (comparison : Comparison) : String :=
  if comparison.first == sheetName then
    "Read the words again. If the reading is wrong, correct the reading, or set the status " ++
    "reading-error. If the words do not say what the intent sheet says, revise the text."
  else
    "Read the words again. If a reading is wrong, correct the reading, or set the status " ++
    "reading-error. If the words can say the two things, revise the text."

/-- The message of the finding of a contested item. -/
private def messageOf (comparison : Comparison) (item : Item) : String :=
  let first := sideName comparison.first true
  let second := sideName comparison.second true
  let differs := item.isCompared && !item.agrees
  let alternative (side : String) (primary : Option String) (alts : List String) :
      List String :=
    if alts.isEmpty then []
    else if differs then [s!"{side} has a live alternative: {"; or ".intercalate alts}."]
    else
      [s!"{side} has a live alternative for {item.topic}: " ++
       s!"{"; or ".intercalate (primary.toList ++ alts)}."]
  " ".intercalate <|
    (if differs then
      [s!"{first} and {sideName comparison.second} do not agree about {item.topic}.",
       s!"{first}: {item.first.getD "nothing"}.", s!"{second}: {item.second.getD "nothing"}.",
       s!"Differences: {", ".intercalate (item.differ.getD [])}."]
     else []) ++
    alternative first item.first item.firstAlts ++
    (if comparison.first == comparison.second then []
     else alternative second item.second item.secondAlts)

/-- The findings of a comparison: one finding of the check `DIFF-<KIND>` for each contested
item. A finding is a warning: it is a sign that the text is open at this place, and the
triage says if a reading or the text is at fault. It rests on the readings of the two
sides; the intent sheet is the word of the author and no reading. -/
def Comparison.findings (comparison : Comparison) : List Finding :=
  comparison.contested.map fun item =>
    let alts := item.firstAlts ++
      (if comparison.first == comparison.second then [] else item.secondAlts)
    { check := s!"DIFF-{item.kind}"
      severity := .warn
      place := item.place
      message := messageOf comparison item
      evidence :=
        [("about", .text item.topic)] ++
        (item.first.map fun text => ("a", Datum.text text)).toList ++
        (item.second.map fun text => ("b", Datum.text text)).toList ++
        (item.differ.map fun parts => ("differ", Datum.texts parts)).toList ++
        (if alts.isEmpty then [] else [("alternatives", .texts alts)])
      repairs := [repairOf comparison]
      readers := ([comparison.first, comparison.second].filter (· != sheetName)).eraseDups }

/-! ## What a side says, as text -/

/-- A place as text, with its words: `p01 [16, 17) "something"`. -/
def placeText (blocks : List Block) (place : Place) : String :=
  s!"{place.para} [{place.span.start}, {place.span.stop})" ++
  ((shortQuote blocks place).map fun text => s!" \"{text}\"").getD ""

/-- A side of a relation as text. -/
private def targetText (blocks : List Block) : Target → String
  | .unit id => s!"the unit {id}"
  | .words place => placeText blocks place

/-- The body of an answer as text. `reading` is the reading of the answer. -/
def Body.summary (blocks : List Block) (reading : Reading) : Body → String
  | .reference (.chain id) cataphoric =>
    s!"the chain {id}" ++
    (((reading.chains.find? (·.id == id)).map fun chain => s!" \"{chain.label}\"").getD "") ++
    (if cataphoric then ", cataphoric" else "")
  | .reference (.bound ante) _ => s!"bound by {placeText blocks ante}"
  | .reference (.discourse range) _ => s!"the part of the text {placeText blocks range}"
  | .reference .expletive _ => "expletive"
  | .reference .generic _ => "generic"
  | .inference premises conclusion mode =>
    s!"{Link.inference.name} from {", ".intercalate premises} to {conclusion}, {mode.name}"
  | .relation link source target =>
    s!"{link.name} from {", ".intercalate (source.map (targetText blocks))} to " ++
    targetText blocks target
  | .unrelated => "no relation"
  | .attribution holder extent endorse =>
    s!"the holder {holder.name}, the endorsement {endorse.name}, the extent " ++
    placeText blocks extent
  | .support units =>
    if units.isEmpty then "no support" else s!"support by {", ".intercalate units}"
  | .question answer =>
    "an open question, " ++ ((answer.map fun id => s!"with the answer {id}").getD "with no answer")
  | .rhetorical asserts => s!"a rhetorical question that asserts {asserts}"
  | .promise gloss delivered =>
    s!"a promise of \"{gloss}\", " ++
    (match delivered with
     | .unit id => s!"delivered by {id}"
     | .outside => "delivered outside the text"
     | .missing => "not delivered")
  | .pointer target =>
    "a pointer at " ++ ((target.map (targetText blocks)).getD "nothing")

/-- An answer as text. -/
def Answer.summary (blocks : List Block) (reading : Reading) : Answer → String
  | .na reason => s!"no answer ({reason.name})"
  | .given body _ => body.summary blocks reading

/-- The live alternatives of an answer, as text. -/
def Answer.liveAlts (blocks : List Block) (reading : Reading) (answer : Answer) : List String :=
  (answer.alternatives.filter (·.status == .live)).map fun alt =>
    alt.body.summary blocks reading

/-- A unit as text: `the unit u1 at p01 [0, 5) "...", with the force assert and the holder
author`. A unit that reports a view has the endorsement of the author too. -/
def TextUnit.summary (blocks : List Block) (unit : TextUnit) : String :=
  s!"the unit {unit.id} at {placeText blocks unit.place}, with the force {unit.force.name}" ++
  (match unit.endorse with
   | some endorse => s!", the holder {unit.holder.name} and the endorsement {endorse.name}"
   | none => s!" and the holder {unit.holder.name}")

/-- What a side says about the thesis, as text. -/
private def thesisText (blocks : List Block) : Option Place → String
  | some place => placeText blocks place
  | none => "no thesis"

/-! ## Two readings -/

/-- The item of the answers of two readers to an obligation. -/
private def answerItem (blocks : List Block) (first second : Reading) (compared : Compared) :
    Item :=
  let obligation := compared.obligation
  { kind := obligation.kind.name
    place := some ⟨obligation.para, obligation.span⟩
    topic := s!"the answer to {obligation.id}"
    first := compared.first.map (·.summary blocks first)
    second := compared.second.map (·.summary blocks second)
    differ := compared.differ
    firstAlts := (compared.first.map (·.liveAlts blocks first)).getD []
    secondAlts := (compared.second.map (·.liveAlts blocks second)).getD [] }

/-- The comparison of two readings of a document with the blocks `blocks` and the obligations
`obligations`. -/
def compareReadings (blocks : List Block) (obligations : List Obligation)
    (first second : Reading) : Comparison :=
  let order := blocks.map (·.id)
  let answers := ((compareAnswers order obligations first second).filter fun compared =>
    compared.isCompared || compared.isOpen).map (answerItem blocks first second)
  let units := compareUnits first second
  let pairs := units.pairs.map fun pair =>
    ({ kind := Kind.unit.name
       place := some pair.first.place
       topic := s!"the units {pair.first.id} and {pair.second.id}"
       first := some (pair.first.summary blocks)
       second := some (pair.second.summary blocks)
       differ := some pair.differ } : Item)
  let thesis := match first.thesisPlace, second.thesisPlace with
    | some one, some other =>
      [({ kind := thesisKind
          place := one <|> other
          topic := "the thesis"
          first := some (thesisText blocks one)
          second := some (thesisText blocks other)
          differ := some (if thesisAgrees one other then [] else ["thesis"]) } : Item)]
    | _, _ => []
  { first := first.reader.id, second := second.reader.id
    items := answers ++ pairs ++ thesis
    firstOnly := units.firstOnly.length, secondOnly := units.secondOnly.length }

/-! ## The intent sheet and a reading -/

/-- The forces of a unit that the author does not assert: a supposition, a question, and
quoted words. -/
def uncommitted : List Force := [.suppose, .question, .quote]

/-- The parts in which a unit of a reader differs from a claim that the author holds at its
words: the force of a unit that the author does not assert; the endorsement of a reported
view that the author does not endorse; the holder of another unit that the author does not
hold. -/
def claimDifferences (unit : TextUnit) : List String :=
  if uncommitted.contains unit.force then ["force"]
  else if unit.force == .report then (if unit.endorse == some .yes then [] else ["endorse"])
  else if unit.holder == .author then []
  else ["holder"]

/-- The name of a claim in a sentence: its id, or its number in the sheet from 1. -/
private def claimName (claim : Claim) (index : Nat) : String :=
  match claim.id with
  | some id => s!"the claim \"{id}\""
  | none => s!"the claim {index + 1}"

/-- The comparison of the intent sheet with a reading of a document with the blocks `blocks`
and the obligations `obligations`. -/
def compareSheet (blocks : List Block) (obligations : List Obligation) (sheet : Intent)
    (reading : Reading) : Comparison :=
  let order := blocks.map (·.id)
  let scope := reading.scope
  let thesis := match sheet.thesis.bind (·.place), reading.thesisPlace with
    | some place, some found =>
      [({ kind := thesisKind
          place := some place
          topic := "the thesis"
          first := some (placeText blocks place)
          second := some (thesisText blocks found)
          differ := some (if thesisAgrees (some place) found then [] else ["thesis"]) } : Item)]
    | _, _ => []
  let answers := obligations.filterMap fun obligation =>
    (reading.answers.lookup obligation.key).bind fun answer =>
      let word : Place := ⟨obligation.para, ⟨obligation.span.start, obligation.span.start + 1⟩⟩
      let referent := sheet.referents.lookup obligation.key
      let differ := referent.bind fun place =>
        match answer with
        | .na _ => some ["answer"]
        | .given body _ =>
          (refView order reading word body).map fun view =>
            if (RefView.words place).agrees view then [] else ["referent"]
      let alts := answer.liveAlts blocks reading
      if differ.isNone && alts.isEmpty then none
      else some ({
        kind := obligation.kind.name
        place := some ⟨obligation.para, obligation.span⟩
        topic := s!"the answer to {obligation.id}"
        first := referent.map (placeText blocks)
        second := some (answer.summary blocks reading)
        differ
        secondAlts := alts } : Item)
  let placed := sheet.claims.zipIdx.filterMap fun (claim, index) =>
    (claim.place.filter fun place => scope.contains place.para).map fun place =>
      (claim, index, place)
  let claims := placed.filterMap fun (claim, index, place) =>
    (bestAligned place reading.units).map fun unit =>
      ({ kind := Kind.unit.name
         place := some place
         topic := claimName claim index
         first := some s!"a claim of the author at {placeText blocks place}"
         second := some (unit.summary blocks)
         differ := some (claimDifferences unit) } : Item)
  let opponents := sheet.opponents.flatMap fun opponent =>
    opponent.paras.eraseDups.filterMap fun para =>
      let units := reading.units.filter (·.place.para == para)
      let holders := (units.map (·.holder.name)).eraseDups
      match (units.map (·.place.span.start)).min?, (units.map (·.place.span.stop)).max? with
      | some start, some stop => some ({
        kind := Kind.unit.name
        place := some ⟨para, ⟨start, stop⟩⟩
        topic := s!"the view of the opponent \"{opponent.id}\" in {para}"
        first := some s!"the view of the opponent \"{opponent.id}\""
        second := some (s!"{counted units.length "unit"} with the " ++
          (if holders.length == 1 then "holder " else "holders ") ++ ", ".intercalate holders)
        differ := some (if holders.any (· != Holder.author.name) then [] else ["holder"]) } : Item)
      | _, _ => none
  { first := sheetName, second := reading.reader.id
    items := answers ++ claims ++ opponents ++ thesis
    firstOnly := placed.length - claims.length }

end Baroco.Read
