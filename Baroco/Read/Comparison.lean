import Baroco.Read.Diff
import Baroco.Read.Intent
import Baroco.Read.Wf

/-!
# Comparisons

A comparison sets two sides against each other: two readings, or the intent
sheet and a reading. Both sides speak about the same things: the answer to an
obligation, the force and holder of some words, the thesis. Each item of a
comparison is one such thing, with what each side says about it as text and
the names of the parts in which the sides differ.

A comparison of two readings has an item for every obligation that both
readers answer and that has an agreement rule, for every pair of aligned
units, for every pair of steps whose conclusions align, and for the thesis.
The rules live in `Baroco/Read/Diff.lean`.

A comparison of the intent sheet with a reading shows where the text fails to
tell a reader what the author meant:

* Thesis: the words the sheet names against the reader's thesis unit.
* Referent: the words the sheet names as antecedent against the reader's
  answer to the obligation.
* Claim with a place: the author holds every claim in the sheet, so the
  reader's unit that aligns with the place must not be a supposition, a
  question or a quotation; if it reports a view, the author must endorse the
  view; otherwise its holder must be the author.
* Opponent: in each paragraph that presents the opponent's view, at least one
  of the reader's units must have a holder other than the author.
* Support of a claim: the author says that some claims support a claim. If
  the claim and all its supports have places, the author is stating a step.
  A reader with a map should have a matching step: its conclusion at a unit
  that aligns with the claim's place, and its premises at units that align
  with the supports' places, one to one as sets. A reader with no map has no
  layer L5, so the comparison skips supports.

The comparison ignores the terms of a sheet: a term is an author's note, not
a place in the text.

A place where the text is open yields a `DIFF-<KIND>` finding:

* An item on which the sides differ is a finding of the comparison. It rests
  on the readings of both sides; the intent sheet is the author's word, not
  a reading.
* An answer with a live alternative is a finding of its reading alone: the
  reader is saying that a careful reader could take the words another way.
  The finding does not depend on the version's other readers.

The comparisons of a version are the intent sheet against each reading, and
every pair of readings.
-/

namespace Baroco.Read

open Baroco.Source
open Baroco.Oblig
open Baroco.Report

/-- Kind name of the item about the thesis. -/
def thesisKind : String := "THESIS"

/-- Kind name of an item about two steps. -/
def stepKind : String := "STEP"

/-- One thing that both sides of a comparison speak about. -/
structure Item where
  /-- Kind of the item: the name of an obligation kind, `STEP` or `THESIS`. -/
  kind : String
  /-- The words of the text that the item is about, if it is about words. -/
  place : Option Place
  /-- How a sentence names the thing, such as `the answer to O:p01:REF:21`. -/
  topic : String
  /-- What the first side says. -/
  first : String
  /-- What the second side says. -/
  second : String
  /-- Names of the parts in which the sides differ; empty if they agree. -/
  differ : List String
  deriving DecidableEq, Repr

/-- Whether both sides of an item agree. -/
def Item.agrees (item : Item) : Bool := item.differ.isEmpty

/-- A comparison of two sides. -/
structure Comparison where
  /-- Name of the first side: a reader's name, or `intent`. -/
  first : String
  /-- Name of the second side: a reader's name. -/
  second : String
  /-- The items, grouped as answers, units, steps, thesis. -/
  items : List Item
  /-- Number of units of the first side with no aligned unit on the second side. For the
  intent sheet, its units are the claims with a place. -/
  firstOnly : Nat := 0
  /-- Number of units of the second side with no aligned unit on the first side. -/
  secondOnly : Nat := 0
  deriving DecidableEq, Repr

/-- The item kinds of a comparison, in the order results list them. -/
def itemKinds : List String :=
  (Kind.all.filter hasRule).map (·.name) ++ [Kind.unit.name, stepKind, thesisKind]

namespace Comparison

/-- Agreement of the sides for each kind: the kind, its number of items, and how many of
those the sides agree on. -/
def rates (comparison : Comparison) : List (String × Nat × Nat) :=
  itemKinds.map fun kind =>
    let ofKind := comparison.items.filter (·.kind == kind)
    (kind, ofKind.length, (ofKind.filter (·.agrees)).length)

/-- The contested items: those on which the sides differ. -/
def contested (comparison : Comparison) : List Item := comparison.items.filter (!·.agrees)

/-- Keeps only the items of the given kinds. -/
def ofKinds (comparison : Comparison) (kinds : List String) : Comparison :=
  { comparison with items := comparison.items.filter fun item => kinds.contains item.kind }

/-- How a sentence names both sides of a comparison: `the intent sheet and the reading of
b1`. -/
def sidesText (comparison : Comparison) : String :=
  if comparison.first == sheetName then
    s!"the intent sheet and the reading of {comparison.second}"
  else if comparison.first == comparison.second then
    s!"the reading of {comparison.first} and the same reading"
  else s!"the readings of {comparison.first} and {comparison.second}"

/-- Agreement of a comparison for the given kinds, as text: for each kind that has items, how
many of them the sides agree on, as in `REF 2 of 3, UNIT 4 of 5`. -/
def agreementText (comparison : Comparison) (kinds : List String) : String :=
  let compared := comparison.rates.filter fun (kind, both, _) => kinds.contains kind && both > 0
  if compared.isEmpty then "no item that a rule compares"
  else ", ".intercalate (compared.map fun (kind, both, agreed) => s!"{kind} {agreed} of {both}")

end Comparison

/-! ## Findings -/

/-- How a sentence names a side: `the intent sheet` or `the reader b1`. `atStart`
capitalises it. -/
private def sideName (name : String) (atStart : Bool := false) : String :=
  let article := if atStart then "The" else "the"
  if name == sheetName then s!"{article} intent sheet" else s!"{article} reader {name}"

/-- Repair for a finding about two readings, in triage order: the reading first, then the
text. -/
private def readingsRepair : String :=
  "Read the words again. If a reading is wrong, correct the reading, or set the status " ++
  "reading-error. If the words can say the two things, revise the text."

/-- Repair for a finding about the intent sheet and a reading. -/
private def sheetRepair : String :=
  "Read the words again. If the reading is wrong, correct the reading, or set the status " ++
  "reading-error. If the words do not say what the intent sheet says, revise the text."

/-- Reports `DIFF-<KIND>` for every item on which the sides differ. Each finding is a
warning: it signals that the text is open at that place, and triage decides whether a
reading or the text is at fault. It rests on the readings of both sides; the intent sheet is
the author's word, not a reading. -/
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

/-- The body of an answer to an obligation as text. `reading` is the reading the answer comes
from. A scope order names each item by its words and the number of its first word. -/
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
author`. For a unit that reports a view, the text also gives the author's endorsement. -/
def TextUnit.summary (blocks : List Block) (unit : TextUnit) : String :=
  s!"the unit {unit.id} at {placeText blocks unit.place}, with the force {unit.force.name}" ++
  (match unit.endorse with
   | some endorse => s!", the holder {unit.holder.name} and the endorsement {endorse.name}"
   | none => s!" and the holder {unit.holder.name}")

/-- A step as text, with the gloss of each of its propositions: `the step s1 from P1 "..." to
C1 "..."`. A proposition missing from the map appears by id only. -/
def stepSummary (reading : Reading) (step : Arg.Step) : String :=
  let named (id : String) : String :=
    id ++ (((reading.map.prop? id).map fun prop => s!" \"{prop.gloss}\"").getD "")
  let prems := if step.prems.isEmpty then "no premise" else ", ".intercalate (step.prems.map named)
  s!"the step {step.id} from {prems} to {named step.concl}"

/-- What a side says about the thesis, as text. -/
private def thesisText (blocks : List Block) : Option Place → String
  | some place => placeText blocks place
  | none => "no thesis"

/-! ## Live alternatives -/

/-- Reports `DIFF-<KIND>` for every obligation whose answer in a reading has a live
alternative. The reader is saying that a careful reader could take the words another way, so
the text is open at that place. The finding rests on this reading alone. -/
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

/-- Compares two readings of the document made of `blocks`, whose obligations are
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

/-- Unit forces that commit the author to nothing: a supposition, a question, a quotation. -/
def uncommitted : List Force := [.suppose, .question, .quote]

/-- Names of the parts in which a reader's unit differs from a claim that the author holds at
the same words: `force` if the unit's force is uncommitted; `endorse` if it reports a view
the author does not endorse; otherwise `holder` if its holder is not the author. -/
def claimDifferences (unit : TextUnit) : List String :=
  if uncommitted.contains unit.force then ["force"]
  else if unit.force == .report then (if unit.endorse == some .yes then [] else ["endorse"])
  else if unit.holder == .author then []
  else ["holder"]

/-- How a sentence names a claim: by its id, or by its position in the sheet counting
from 1. -/
private def claimName (claim : Claim) (index : Nat) : String :=
  match claim.id with
  | some id => s!"the claim \"{id}\""
  | none => s!"the claim {index + 1}"

/-- Compares the intent sheet with a reading of the document made of `blocks`, whose
obligations are `obligations`. -/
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

/-- Compares every pair of readings in a list, in list order. -/
private def pairsOf (blocks : List Block) (obligations : List Obligation) :
    List Reading → List Comparison
  | [] => []
  | first :: rest =>
    rest.map (compareReadings blocks obligations first) ++ pairsOf blocks obligations rest

/-- The comparisons of a version: the intent sheet against each well-formed reading, then
every pair of well-formed readings, in list order. `readings` are sorted by reader name. -/
def comparisonsOf (blocks : List Block) (obligations : List Obligation) (sheet : Option Intent)
    (readings : List Reading) : List Comparison :=
  let sound := wellFormed blocks readings
  (sheet.toList.flatMap fun intent => sound.map (compareSheet blocks obligations intent)) ++
    pairsOf blocks obligations sound

end Baroco.Read
