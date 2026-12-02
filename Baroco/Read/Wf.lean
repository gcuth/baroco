import Baroco.Counted
import Baroco.Read.Reading
import Baroco.Report.Finding

/-!
# The form of a reading: the checks `READ-WF-*`

A reading names things by id, and it names words by place. These checks make
sure that each name names something (the specification, section 7.4):

* `READ-WF-ID`: each id names one chain or one unit;
* `READ-WF-RESOLVE`: a context, an answer and the gist name units and
  chains that the reading has;
* `READ-WF-SPAN`: the words of a chain, of a unit and of an answer are words
  of a paragraph of the document;
* `READ-WF-CTX`: the context of a unit is the root, or a supposition that
  starts before the unit, so the contexts are a tree;
* `READ-WF-READER`: a reader with the independence `fresh` saw only what a
  blind packet holds.

Each finding is an error and names the reader. A reading with no finding is
well-formed: only such a reading takes part in the other checks. The checks
do not read the obligations of the document. An answer to an obligation that
the document does not have is a matter of the discharge of the obligations.

A finding points at words where the fault has words: at a unit, or at the
first word of the obligation of an answer. A fault of a span has no words, so
its finding has no place.
-/

namespace Baroco.Read

open Baroco.Source
open Baroco.Report
open Baroco.Oblig

/-- The number of words of each paragraph of a document. A punctuation mark is a word
here, as in a span. -/
private def sizesOf (blocks : List Block) : List (ParaId × Nat) :=
  blocks.map fun block => (block.id, block.words.length)

/-- Is the place a place of a document: has it a word, and are its words those of one of the
paragraphs? -/
private def isInside (sizes : List (ParaId × Nat)) (place : Place) : Bool :=
  place.span.start < place.span.stop && (sizes.lookup place.para).any (place.span.stop ≤ ·)

/-- A place, if it is a place of the document. -/
private def shown (sizes : List (ParaId × Nat)) (place : Place) : Option Place :=
  if isInside sizes place then some place else none

/-- A finding of a check of the form of a reading. -/
private def fault (reading : Reading) (check : String) (place : Option Place) (message : String)
    (evidence : List (String × Datum)) (repair : String) : Finding :=
  { check, severity := .error, place, message, evidence, repairs := [repair]
    readers := [reading.reader.id] }

/-- The first word of the obligation of a key, as a place. -/
private def wordOf (key : Key) : Place := ⟨key.para, ⟨key.word, key.word + 1⟩⟩

/-! ## Ids -/

/-- The findings of `READ-WF-ID`: an id that names more than one chain or unit. The finding
points at the first unit with the id. -/
private def idFindings (sizes : List (ParaId × Nat)) (reading : Reading) : List Finding :=
  let ids := reading.ids
  (ids.filter fun id => ids.count id > 1).eraseDups.map fun id =>
    let place := (reading.units.filter (·.id == id)).findSome? fun unit => shown sizes unit.place
    fault reading "READ-WF-ID" place
      (s!"The id \"{id}\" names {ids.count id} things of the reading. An id names one chain " ++
       "or one unit.")
      [("id", .text id), ("count", .count (ids.count id))]
      "Give each chain and each unit an id of its own."

/-! ## Names that name nothing -/

/-- The repair for the name of a unit that the reading does not have. -/
private def unitRepair : String := "Give the unit in the field units, or correct the id."

/-- The repair for the name of a chain that the reading does not have. -/
private def chainRepair : String := "Give the chain in the field chains, or correct the id."

/-- The findings of `READ-WF-RESOLVE`: a context, an answer or the gist that names a unit or
a chain that the reading does not have. -/
private def resolveFindings (sizes : List (ParaId × Nat)) (reading : Reading) : List Finding :=
  let hasUnit (id : String) : Bool := reading.units.any (·.id == id)
  let hasChain (id : String) : Bool := reading.chains.any (·.id == id)
  let ofUnits := reading.units.filterMap fun unit =>
    match unit.ctx with
    | .within opener =>
      if hasUnit opener then none else
        some <| fault reading "READ-WF-RESOLVE" (shown sizes unit.place)
          (s!"The unit \"{unit.id}\" has the context \"{opener}\", and the reading has no " ++
           s!"unit \"{opener}\".")
          [("unit", .text unit.id), ("id", .text opener)] unitRepair
    | .root => none
  let ofAnswers := reading.answers.flatMap fun (key, answer) =>
    let named (what : String) (id : String) (repair : String) : Finding :=
      fault reading "READ-WF-RESOLVE" (shown sizes (wordOf key))
        (s!"The answer to {key.toString} names the {what} \"{id}\", and the reading has no " ++
         s!"such {what}.")
        [("obligation", .text key.toString), ("id", .text id)] repair
    (((answer.bodies.flatMap (·.units)).eraseDups.filter (!hasUnit ·)).map
      (named "unit" · unitRepair)) ++
    (((answer.bodies.flatMap (·.chains)).eraseDups.filter (!hasChain ·)).map
      (named "chain" · chainRepair))
  let ofGist := match reading.gist with
    | some gist =>
      ((gist.thesis.toList ++ gist.supports ++ gist.unargued).eraseDups.filter (!hasUnit ·)).map
        fun id =>
          fault reading "READ-WF-RESOLVE" none
            (s!"The gist names the unit \"{id}\", and the reading has no such unit.")
            [("gist", .text id)] unitRepair
    | none => []
  ofUnits ++ ofAnswers ++ ofGist

/-! ## Spans -/

/-- The finding of `READ-WF-SPAN` for a place of the thing `subject`, if the place is no place
of the document. `named` is the evidence that names the thing. -/
private def spanFinding (sizes : List (ParaId × Nat)) (reading : Reading) (subject : String)
    (named : String × Datum) (place : Place) : Option Finding :=
  let span := s!"[{place.span.start}, {place.span.stop})"
  let problem : Option String :=
    if place.span.start ≥ place.span.stop then some s!"the span {span}, which has no word."
    else match sizes.lookup place.para with
      | none =>
        some s!"the words {span} of {place.para}, and the document has no such paragraph."
      | some size =>
        if place.span.stop ≤ size then none
        else some s!"the words {span} of {place.para}, and the paragraph has {counted size "word"}."
  problem.map fun text =>
    fault reading "READ-WF-SPAN" none s!"{subject} has {text}"
      [named, ("para", .text place.para.toString), ("start", .count place.span.start),
       ("stop", .count place.span.stop)]
      "Call words for the numbers of the words of the paragraph, and correct the span."

/-- The findings of `READ-WF-SPAN`: the words of a chain, of a unit or of an answer that are
no words of a paragraph of the document. -/
private def spanFindings (sizes : List (ParaId × Nat)) (reading : Reading) : List Finding :=
  (reading.chains.flatMap fun chain => chain.mentions.eraseDups.filterMap
    (spanFinding sizes reading s!"The chain \"{chain.id}\"" ("chain", .text chain.id))) ++
  (reading.units.filterMap fun unit =>
    spanFinding sizes reading s!"The unit \"{unit.id}\"" ("unit", .text unit.id) unit.place) ++
  (reading.answers.flatMap fun (key, answer) =>
    (answer.bodies.flatMap (·.places)).eraseDups.filterMap
      (spanFinding sizes reading s!"The answer to {key.toString}"
        ("obligation", .text key.toString)))

/-! ## Contexts -/

/-- Does the place `first` start before the place `second` in the order of the text? `order`
has the paragraphs of the document in the order of the text. A place of no paragraph of the
document starts before nothing. -/
private def startsBefore (order : List ParaId) (first second : Place) : Bool :=
  match order.idxOf? first.para, order.idxOf? second.para with
  | some a, some b => a < b || (a == b && first.span.start < second.span.start)
  | _, _ => false

/-- The findings of `READ-WF-CTX`: a unit whose context is a unit that is no supposition, or
a supposition that does not start before the unit. A supposition opens a context for the
units after it, so the contexts are a tree. -/
private def ctxFindings (blocks : List Block) (sizes : List (ParaId × Nat)) (reading : Reading) :
    List Finding :=
  let order := blocks.map (·.id)
  let repair := "Give the context root, or the id of the supposition that is open."
  reading.units.filterMap fun unit =>
    match unit.ctx with
    | .root => none
    | .within id =>
      (reading.units.find? (·.id == id)).bind fun opener =>
        let start := s!"The unit \"{unit.id}\" has the context \"{id}\", and the unit \"{id}\" "
        let problem : Option String :=
          if opener.force != .suppose then
            some (s!"has the force \"{opener.force.name}\". Only a unit with the force " ++
                  s!"\"{Force.suppose.name}\" opens a context.")
          else if startsBefore order opener.place unit.place then none
          else
            some ("does not start before it. A supposition opens a context for the units " ++
                  "after it.")
        problem.map fun text =>
          fault reading "READ-WF-CTX" (shown sizes unit.place) (start ++ text)
            [("unit", .text unit.id), ("ctx", .text id)] repair

/-! ## The record of the reader -/

/-- The finding of `READ-WF-READER`: a record with the independence `fresh` that names
something that a blind packet does not hold. -/
private def readerFindings (reading : Reading) : List Finding :=
  let reader := reading.reader
  if reader.keepsFresh then []
  else
    let seen := (reader.saw.filter (!·.inPacket)).map (·.name)
    [fault reading "READ-WF-READER" none
      (s!"The record of the reader \"{reader.id}\" has the independence " ++
       s!"\"{reader.independence.name}\", and it says that the reader saw " ++
       s!"{", ".intercalate (seen.map fun name => s!"\"{name}\"")}. A fresh reader sees only a " ++
       "blind packet: the text, the words and the syntax annotations.")
      [("saw", .texts seen)]
      "Give the independence shared, or correct the field saw."]

/-- The findings of the checks `READ-WF-*` for a reading of a document with the blocks
`blocks`. A reading with no finding is well-formed. -/
def validate (blocks : List Block) (reading : Reading) : List Finding :=
  let sizes := sizesOf blocks
  idFindings sizes reading ++ resolveFindings sizes reading ++ spanFindings sizes reading ++
    ctxFindings blocks sizes reading ++ readerFindings reading

end Baroco.Read
