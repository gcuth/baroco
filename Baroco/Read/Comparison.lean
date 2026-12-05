import Baroco.Read.Diff
import Baroco.Read.Intent
import Baroco.Read.Wf

/-!
# A comparison: two readings, or the intent sheet and a reading

A comparison has two sides. Each side says something about the same things:
the answer to an obligation, the force and the holder of some words, the
thesis. An item of a comparison is one such thing, with what each side says
about it as text, and with the parts in which the two sides differ.

The comparison of two readings has an item for each obligation that the two
readers answer and that has a rule of agreement, for each pair of aligned
units, for each pair of steps whose conclusions align, and for the thesis
(`Baroco/Read/Diff.lean` has the rules).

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
  of the reader at least has another holder than the author;
* the support of a claim: the author says that some claims support a claim.
  If the claim and each of these claims have a place, the author states a
  step. A reader with a map has a step for it: its conclusion is at a unit
  that aligns with the place of the claim, and its premises are at units
  that align with the places of the supports, one to one as sets. A reader
  with no map has no layer L5, so the comparison does not read the support.

The comparison does not read the terms of a sheet: a term of the sheet is a
note of the author, and no place of the text.

A place where the text is open has a finding of the check `DIFF-<KIND>`:

* an item in which the two sides differ is a finding of the comparison. It
  rests on the readings of the two sides; the intent sheet is the word of the
  author and no reading.
* an answer with a live alternative is a finding of its reading alone: the
  reader says that a careful reader could take the words in a second way.
  The finding does not depend on the other readers of the version.

The comparisons of a version are the intent sheet with each reading, and
each two readings.
-/

namespace Baroco.Read

open Baroco.Source
open Baroco.Oblig
open Baroco.Report

/-- The name of the kind of the item about the thesis. -/
def thesisKind : String := "THESIS"

/-- The name of the kind of an item about two steps. -/
def stepKind : String := "STEP"

/-- One thing that the two sides of a comparison speak about. -/
structure Item where
  /-- The kind of the item: the name of a kind of obligation, or `THESIS`. -/
  kind : String
  /-- The words of the text that the item is about, if it is about words. -/
  place : Option Place
  /-- The name of the thing in a sentence, such as `the answer to O:p01:REF:21`. -/
  topic : String
  /-- What the first side says. -/
  first : String
  /-- What the second side says. -/
  second : String
  /-- The parts in which the two sides differ, by name: no part if they agree. -/
  differ : List String
  deriving DecidableEq, Repr

/-- Do the two sides of an item agree? -/
def Item.agrees (item : Item) : Bool := item.differ.isEmpty

/-- A comparison of two sides. -/
structure Comparison where
  /-- The name of the first side: the name of a reader, or `intent`. -/
  first : String
  /-- The name of the second side: the name of a reader. -/
  second : String
  /-- The items, in the order of the kinds of things: answers, units, steps, thesis. -/
  items : List Item
  /-- The number of units of the first side with no aligned unit of the second side: for
  the intent sheet, the claims with a place. -/
  firstOnly : Nat := 0
  /-- The number of units of the second side with no aligned unit of the first side. -/
  secondOnly : Nat := 0
  deriving DecidableEq, Repr

/-- The kinds of the items of a comparison, in the order of a result. -/
def itemKinds : List String :=
  (Kind.all.filter hasRule).map (·.name) ++ [Kind.unit.name, stepKind, thesisKind]

namespace Comparison

/-- The agreement of the two sides for each kind: the kind, the number of its items, and the
number of them in which the sides agree. -/
def rates (comparison : Comparison) : List (String × Nat × Nat) :=
  itemKinds.map fun kind =>
    let ofKind := comparison.items.filter (·.kind == kind)
    (kind, ofKind.length, (ofKind.filter (·.agrees)).length)

/-- The contested items of a comparison: those in which the two sides differ. -/
def contested (comparison : Comparison) : List Item := comparison.items.filter (!·.agrees)

/-- The comparison with the items of the kinds `kinds` only. -/
def ofKinds (comparison : Comparison) (kinds : List String) : Comparison :=
  { comparison with items := comparison.items.filter fun item => kinds.contains item.kind }

/-- The two sides of a comparison in a sentence: `the intent sheet and the reading of b1`. -/
def sidesText (comparison : Comparison) : String :=
  if comparison.first == sheetName then
    s!"the intent sheet and the reading of {comparison.second}"
  else if comparison.first == comparison.second then
    s!"the reading of {comparison.first} and the same reading"
  else s!"the readings of {comparison.first} and {comparison.second}"

/-- The agreement of a comparison for the kinds `kinds`, as text: for each kind with an
item, the number of the items in which the sides agree, as in `REF 2 of 3, UNIT 4 of 5`. -/
def agreementText (comparison : Comparison) (kinds : List String) : String :=
  let compared := comparison.rates.filter fun (kind, both, _) => kinds.contains kind && both > 0
  if compared.isEmpty then "no item that a rule compares"
  else ", ".intercalate (compared.map fun (kind, both, agreed) => s!"{kind} {agreed} of {both}")

end Comparison

/-! ## The findings -/

/-- The name of a side in a sentence: `the intent sheet`, or `the reader b1`. `atStart` gives
the name a capital letter. -/
private def sideName (name : String) (atStart : Bool := false) : String :=
  let article := if atStart then "The" else "the"
  if name == sheetName then s!"{article} intent sheet" else s!"{article} reader {name}"

/-- The repair of a finding about two readings, by the order of the triage: the reading
first, and then the text. -/
private def readingsRepair : String :=
  "Read the words again. If a reading is wrong, correct the reading, or set the status " ++
  "reading-error. If the words can say the two things, revise the text."

/-- The repair of a finding about the intent sheet and a reading. -/
private def sheetRepair : String :=
  "Read the words again. If the reading is wrong, correct the reading, or set the status " ++
  "reading-error. If the words do not say what the intent sheet says, revise the text."

/-- The findings of a comparison: one finding of the check `DIFF-<KIND>` for each item in
which the two sides differ. A finding is a warning: it is a sign that the text is open at
this place, and the triage says if a reading or the text is at fault. It rests on the
readings of the two sides; the intent sheet is the word of the author and no reading. -/
def Comparison.findings (comparison : Comparison) : List Finding :=
  let first := sideName comparison.first true
  let second := sideName comparison.second true
  comparison.contested.map fun item =>
    { check := s!"DIFF-{item.kind}"
      severity := .warn
      place := item.place
      message :=
        s!"{first} and {sideName comparison.second} do not agree about {item.topic}. " ++
        s!"{first}: {item.first}. {second}: {item.second}. " ++
        s!"Differences: {", ".intercalate item.differ}."
      evidence :=
        [("about", .text item.topic), ("a", .text item.first), ("b", .text item.second),
         ("differ", .texts item.differ)]
      repairs := [if comparison.first == sheetName then sheetRepair else readingsRepair]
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

/-- The body of an answer to an obligation as text. `reading` is the reading of the answer.
An order names each item with its words and with the number of its first word. -/
def Body.summary (blocks : List Block) (reading : Reading) (obligation : Obligation) :
    Body → String
  | .reference (.chain id) cataphoric =>
    s!"the chain {id}" ++
    (((reading.chains.find? (·.id == id)).map fun chain => s!" \"{chain.label}\"").getD "") ++
    (if cataphoric then ", cataphoric" else "")
  | .reference (.bound ante) _ => s!"bound by {placeText blocks ante}"
  | .reference (.discourse words) _ => s!"the part of the text {placeText blocks words}"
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
  | .order words =>
    let named := words.map fun word =>
      let quote := (obligation.items.find? (·.start == word)).bind fun item =>
        shortQuote blocks ⟨obligation.para, item⟩
      ((quote.map fun text => s!"\"{text}\" ").getD "") ++ s!"({word})"
    s!"the order {", ".intercalate named}"
  | .modality which => s!"the modality {which.name}"
  | .quantity force domain => s!"the force {force.name}, of the domain \"{domain}\""
  | .denial claim =>
    "a denial of a claim that " ++
    ((claim.map fun id => s!"the unit {id} puts forward").getD "nobody puts forward")
  | .defined unit => s!"the sense that the unit {unit} defines"
  | .background => "a background term"
  | .sense id => s!"the sense {id}"
  | .definite .unique => "definite as the one thing of its kind"
  | .definite (.bridging anchor) => s!"definite by a bridge from {placeText blocks anchor}"
  | .definite .familiar => "definite as a thing that the reader knows"
  | .compared (.words place) => s!"a comparison with {placeText blocks place}"
  | .compared (.gloss text) => s!"a comparison with \"{text}\""
  | .instanceOf general =>
    (general.map fun unit => s!"an example of the claim of the unit {unit}").getD
      "an example of no claim of the text"
  | .quoted source =>
    (source.map fun key => s!"a quotation of the source {key}").getD "a quotation with no source"
  | .cited claim =>
    (claim.map fun unit => s!"a citation for the claim of the unit {unit}").getD
      "a citation for no claim of the text"
  | .range scale =>
    (scale.map fun gloss => s!"a range on the scale \"{gloss}\"").getD "two ends with no scale"

/-- An answer to an obligation as text. -/
def Answer.summary (blocks : List Block) (reading : Reading) (obligation : Obligation) :
    Answer → String
  | .na reason => s!"no answer ({reason.name})"
  | .given body _ => body.summary blocks reading obligation

/-- The live alternatives of an answer to an obligation, as text. -/
def Answer.liveAlts (blocks : List Block) (reading : Reading) (obligation : Obligation)
    (answer : Answer) : List String :=
  (answer.alternatives.filter (·.status == .live)).map fun alt =>
    alt.body.summary blocks reading obligation

/-- A unit as text: `the unit u1 at p01 [0, 5) "...", with the force assert and the holder
author`. A unit that reports a view has the endorsement of the author too. -/
def TextUnit.summary (blocks : List Block) (unit : TextUnit) : String :=
  s!"the unit {unit.id} at {placeText blocks unit.place}, with the force {unit.force.name}" ++
  (match unit.endorse with
   | some endorse => s!", the holder {unit.holder.name} and the endorsement {endorse.name}"
   | none => s!" and the holder {unit.holder.name}")

/-- A step as text, with the gloss of each of its propositions: `the step s1 from P1 "..." to
C1 "..."`. A proposition that the map does not have has its id only. -/
def stepSummary (reading : Reading) (step : Arg.Step) : String :=
  let named (id : String) : String :=
    id ++ (((reading.map.prop? id).map fun prop => s!" \"{prop.gloss}\"").getD "")
  let prems := if step.prems.isEmpty then "no premise" else ", ".intercalate (step.prems.map named)
  s!"the step {step.id} from {prems} to {named step.concl}"

/-- What a side says about the thesis, as text. -/
private def thesisText (blocks : List Block) : Option Place → String
  | some place => placeText blocks place
  | none => "no thesis"

/-! ## The live alternatives of a reading -/

/-- The findings of the live alternatives of a reading: one finding of the check
`DIFF-<KIND>` for each obligation whose answer has a live alternative. The reader says that
a careful reader could take the words in a second way, so the text is open at this place.
The finding rests on this reading alone. -/
def liveFindings (blocks : List Block) (obligations : List Obligation) (reading : Reading) :
    List Finding :=
  obligations.filterMap fun obligation =>
    (reading.answers.lookup obligation.key).bind fun answer =>
      let alts := answer.liveAlts blocks reading obligation
      let primary := answer.summary blocks reading obligation
      let topic := s!"the answer to {obligation.id}"
      if alts.isEmpty then none
      else some {
        check := s!"DIFF-{obligation.kind.name}"
        severity := .warn
        place := some ⟨obligation.para, obligation.span⟩
        message :=
          s!"{sideName reading.reader.id true} has a live alternative for {topic}: " ++
          s!"{"; or ".intercalate (primary :: alts)}."
        evidence := [("about", .text topic), ("a", .text primary), ("alternatives", .texts alts)]
        repairs := [readingsRepair]
        readers := [reading.reader.id] }

/-! ## Two readings -/

/-- The comparison of two readings of a document with the blocks `blocks` and the obligations
`obligations`. -/
def compareReadings (blocks : List Block) (obligations : List Obligation)
    (first second : Reading) : Comparison :=
  let order := blocks.map (·.id)
  let answers := (compareAnswers order obligations first second).filterMap fun compared =>
    match compared.first, compared.second, compared.differ with
    | some one, some other, some differ =>
      some ({
        kind := compared.obligation.kind.name
        place := some ⟨compared.obligation.para, compared.obligation.span⟩
        topic := s!"the answer to {compared.obligation.id}"
        first := one.summary blocks first compared.obligation
        second := other.summary blocks second compared.obligation
        differ } : Item)
    | _, _, _ => none
  let units := compareUnits first second
  let pairs := units.pairs.map fun pair =>
    ({ kind := Kind.unit.name
       place := some pair.first.place
       topic := s!"the units {pair.first.id} and {pair.second.id}"
       first := pair.first.summary blocks
       second := pair.second.summary blocks
       differ := pair.differ } : Item)
  let steps := (compareSteps first second).map fun pair =>
    ({ kind := stepKind
       place := ((first.expressing pair.first.concl).find? fun unit =>
         (second.expressing pair.second.concl).any fun other => aligns unit.place other.place).map
           (·.place)
       topic := s!"the steps {pair.first.id} and {pair.second.id}"
       first := stepSummary first pair.first
       second := stepSummary second pair.second
       differ := if premisesAgree first second pair.first pair.second then [] else ["premises"]
       } : Item)
  let thesis := match first.thesisPlace, second.thesisPlace with
    | some one, some other =>
      [({ kind := thesisKind
          place := one <|> other
          topic := "the thesis"
          first := thesisText blocks one
          second := thesisText blocks other
          differ := if thesisAgrees one other then [] else ["thesis"] } : Item)]
    | _, _ => []
  { first := first.reader.id, second := second.reader.id
    items := answers ++ pairs ++ steps ++ thesis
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
          first := placeText blocks place
          second := thesisText blocks found
          differ := if thesisAgrees (some place) found then [] else ["thesis"] } : Item)]
    | _, _ => []
  let referents := obligations.filterMap fun obligation =>
    match sheet.referents.lookup obligation.key, reading.answers.lookup obligation.key with
    | some place, some answer =>
      let word : Place := ⟨obligation.para, ⟨obligation.span.start, obligation.span.start + 1⟩⟩
      let differ : Option (List String) := match answer with
        | .na _ => some ["answer"]
        | .given body _ =>
          (refView order reading word body).map fun view =>
            if (RefView.words place).agrees view then [] else ["referent"]
      differ.map fun parts =>
        ({ kind := obligation.kind.name
           place := some ⟨obligation.para, obligation.span⟩
           topic := s!"the answer to {obligation.id}"
           first := placeText blocks place
           second := answer.summary blocks reading obligation
           differ := parts } : Item)
    | _, _ => none
  let placed := sheet.claims.zipIdx.filterMap fun (claim, index) =>
    (claim.place.filter fun place => scope.contains place.para).map fun place =>
      (claim, index, place)
  let claims := placed.filterMap fun (claim, index, place) =>
    (bestAligned place reading.units).map fun unit =>
      ({ kind := Kind.unit.name
         place := some place
         topic := claimName claim index
         first := s!"a claim of the author at {placeText blocks place}"
         second := unit.summary blocks
         differ := claimDifferences unit } : Item)
  let opponents := sheet.opponents.flatMap fun opponent =>
    opponent.paras.eraseDups.filterMap fun para =>
      let units := reading.units.filter (·.place.para == para)
      let holders := (units.map (·.holder.name)).eraseDups
      match (units.map (·.place.span.start)).min?, (units.map (·.place.span.stop)).max? with
      | some start, some stop => some ({
        kind := Kind.unit.name
        place := some ⟨para, ⟨start, stop⟩⟩
        topic := s!"the view of the opponent \"{opponent.id}\" in {para}"
        first := s!"the view of the opponent \"{opponent.id}\""
        second := s!"{counted units.length "unit"} with the " ++
          (if holders.length == 1 then "holder " else "holders ") ++ ", ".intercalate holders
        differ := if holders.any (· != Holder.author.name) then [] else ["holder"] } : Item)
      | _, _ => none
  let isAt (prop : String) (words : Place) : Bool :=
    (reading.expressing prop).any fun unit => aligns unit.place words
  let supports := if reading.map.isEmpty then [] else
    placed.filterMap fun (claim, index, place) =>
      let places := claim.supportedBy.filterMap fun id =>
        ((sheet.claims.find? (·.id == some id)).bind (·.place)).filter fun words =>
          scope.contains words.para
      if claim.supportedBy.isEmpty || places.length != claim.supportedBy.length then none
      else
        let agrees (step : Arg.Step) : Bool :=
          places.all (fun words => step.prems.any (isAt · words)) &&
          step.prems.all fun prem => places.any (isAt prem)
        let candidates := reading.map.steps.filter fun step => isAt step.concl place
        let found := candidates.find? agrees <|> candidates.head?
        some ({
          kind := stepKind
          place := some place
          topic := s!"the support of {claimName claim index}"
          first := s!"the support by {", ".intercalate (places.map (placeText blocks))}"
          second := (found.map (stepSummary reading)).getD "no step to these words"
          differ := match found with
            | none => ["step"]
            | some step => if agrees step then [] else ["premises"] } : Item)
  { first := sheetName, second := reading.reader.id
    items := referents ++ claims ++ opponents ++ supports ++ thesis
    firstOnly := placed.length - claims.length }

/-! ## The comparisons of a version -/

/-- The comparison of each two readings of a list, in the order of the list. -/
private def pairsOf (blocks : List Block) (obligations : List Obligation) :
    List Reading → List Comparison
  | [] => []
  | first :: rest =>
    rest.map (compareReadings blocks obligations first) ++ pairsOf blocks obligations rest

/-- The comparisons of a version: the intent sheet with each well-formed reading, and then
each two well-formed readings, in the order of the list. `readings` are in the order of the
names of their readers. -/
def comparisonsOf (blocks : List Block) (obligations : List Obligation) (sheet : Option Intent)
    (readings : List Reading) : List Comparison :=
  let sound := wellFormed blocks readings
  (sheet.toList.flatMap fun intent => sound.map (compareSheet blocks obligations intent)) ++
    pairsOf blocks obligations sound

end Baroco.Read
