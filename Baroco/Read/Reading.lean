import Baroco.Arg.Map
import Baroco.Read.Forms
import Baroco.Read.Reader
import Baroco.Read.Review
import Baroco.Sort

/-!
# The reading of a text

A reading is what one reader says about the text of a version (the
specification, section 7.4): the chains of the things that the text refers to
(layer L3), the units of the discourse and the answers to the obligations
(layer L4), the argument map (layer L5, `Baroco/Arg/Map.lean`), and a gist.

A chain is one thing with the places where the text mentions it. A unit is
some words of one paragraph that do one thing: they assert, suppose, define,
ask. A unit has a force, a holder and a context. The context is the root, or
the supposition that opened it. A unit can express propositions of the map.

A reader can send a reading in more than one call. The server merges the
sections of a call into the stored reading by id: a chain, a unit, an answer,
a proposition, a step or an attack takes the place of the stored item with
its id. The gist and the thesis of a call take the place of the stored ones.
A call can also name ids to remove. The sections of the result are in a fixed
order, so the same call a second time changes nothing.

A reader can read a part of a document. The reading reads the paragraphs in
which it has a unit or an answer (`scope`), and the checks of the reading ask
for each answer in these paragraphs only.

Each id of a chain, of a unit or of an item of the map names one thing in a
reading. The merge does not make this sure: two items with one id stay two
items, and a check reports them.
-/

namespace Baroco.Read

open Baroco.Source
open Baroco.Oblig

/-- The kind of thing that a chain is about. -/
inductive ChainKind where
  /-- A person. -/
  | person
  /-- People as a group, or an organisation. -/
  | group
  /-- A thing that a person can see or touch. -/
  | object
  /-- A place. -/
  | place
  /-- Something that happens. -/
  | event
  /-- An abstract thing: a property, a number, an idea. -/
  | abstract
  /-- A claim, a view or an argument. -/
  | claim
  /-- A text or a part of a text. -/
  | text
  /-- A thing of no other kind. -/
  | other
  deriving DecidableEq, Repr

namespace ChainKind

/-- Each kind. -/
def all : List ChainKind :=
  [.person, .group, .object, .place, .event, .abstract, .claim, .text, .other]

/-- The name of a kind on the wire. -/
def name : ChainKind → String
  | .person => "person"
  | .group => "group"
  | .object => "object"
  | .place => "place"
  | .event => "event"
  | .abstract => "abstract"
  | .claim => "claim"
  | .text => "text"
  | .other => "other"

/-- The kind with the name `name`. -/
def parse (name : String) : Option ChainKind := all.find? (·.name == name)

end ChainKind

/-- A chain: one thing, and the places where the text mentions it. -/
structure Chain where
  /-- The id of the chain, such as `e1`. -/
  id : String
  /-- A short name of the thing, for a reader of a report. -/
  label : String
  /-- The kind of thing. -/
  kind : ChainKind
  /-- The mentions. -/
  mentions : List Place
  deriving DecidableEq, Repr

/-- What the words of a unit do. -/
inductive Force where
  /-- The words say that something is so. -/
  | assert
  /-- The words suppose something for the sake of an argument. -/
  | suppose
  /-- The words say what a term means. -/
  | define
  /-- The words lay down how the text uses a term. -/
  | stipulate
  /-- The words ask. -/
  | question
  /-- The words tell the reader to do something. -/
  | direct
  /-- The words say what the text does later. -/
  | promise
  /-- The words bring back what the text said. -/
  | recall
  /-- The words grant a point to an opponent. -/
  | concede
  /-- The words say that something is not so. -/
  | deny
  /-- The words give the view of another holder. -/
  | report
  /-- The words give an example. -/
  | exemplify
  /-- The words are a quotation. -/
  | quote
  /-- The words are about the text. The name on the wire is `meta`. -/
  | metatext
  /-- The words are an aside. -/
  | aside
  deriving DecidableEq, Repr

namespace Force

/-- Each force, in the order of the specification. -/
def all : List Force :=
  [.assert, .suppose, .define, .stipulate, .question, .direct, .promise, .recall, .concede,
   .deny, .report, .exemplify, .quote, .metatext, .aside]

/-- The name of a force on the wire. -/
def name : Force → String
  | .assert => "assert"
  | .suppose => "suppose"
  | .define => "define"
  | .stipulate => "stipulate"
  | .question => "question"
  | .direct => "direct"
  | .promise => "promise"
  | .recall => "recall"
  | .concede => "concede"
  | .deny => "deny"
  | .report => "report"
  | .exemplify => "exemplify"
  | .quote => "quote"
  | .metatext => "meta"
  | .aside => "aside"

/-- The force with the name `name`. -/
def parse (name : String) : Option Force := all.find? (·.name == name)

end Force

/-- A unit of the discourse: some words of one paragraph that do one thing. -/
structure TextUnit where
  /-- The id of the unit, such as `u1`. -/
  id : String
  /-- The words. -/
  place : Place
  /-- What the words do. -/
  force : Force
  /-- Who holds what the words say. -/
  holder : Holder
  /-- The context. -/
  ctx : Ctx
  /-- For a unit that reports a view: the endorsement of the author. -/
  endorse : Option Endorse := none
  /-- The propositions of the map that the unit expresses, each by its id. -/
  props : List String := []
  deriving DecidableEq, Repr

/-- The gist of a text for a reader. -/
structure Gist where
  /-- The unit that states the thesis, if the reader can name one. -/
  thesis : Option String
  /-- The units that support the thesis. -/
  supports : List String
  /-- The units that the text gives with no argument. -/
  unargued : List String
  deriving DecidableEq, Repr

/-- The reading of a version by one reader. -/
structure Reading where
  /-- The record of the reader. -/
  reader : Reader
  /-- The chains. -/
  chains : List Chain := []
  /-- The units. -/
  units : List TextUnit := []
  /-- The answers, each with the key of its obligation. -/
  answers : List (Key × Answer) := []
  /-- The argument map. A reading with an empty map has no layer L5. -/
  map : Arg.ArgMap := {}
  /-- The forms of the propositions. A reading with no symbol and no form has no layer L6. -/
  forms : Forms := {}
  /-- The gist, if the reader gave one. -/
  gist : Option Gist := none
  /-- The reviews of the forms of other readers. -/
  reviews : List Review := []
  deriving DecidableEq, Repr

namespace Reading

/-- The ids of the chains, of the units and of the items of the map of a reading. -/
def ids (reading : Reading) : List String :=
  reading.chains.map (·.id) ++ reading.units.map (·.id) ++ reading.map.ids

/-- The paragraphs that a reading reads: those in which it has a unit or the answer to an
obligation, in the order of their numbers. Within such a paragraph, the reading answers each
obligation. A chain can have a mention in another paragraph, and an answer can name words of
another paragraph: the reading does not read a paragraph for this. -/
def scope (reading : Reading) : List ParaId :=
  sortBy (fun first second => first.number < second.number)
    (reading.units.map (·.place.para) ++ reading.answers.map (·.1.para)).eraseDups

/-- Is the unit `first` before the unit `second`: by the paragraph, then by the first word,
then the longer unit, then by the id? -/
private def unitBefore (first second : TextUnit) : Bool :=
  let a := first.place
  let b := second.place
  a.para.number < b.para.number ||
  (a.para == b.para &&
    (a.span.start < b.span.start ||
     (a.span.start == b.span.start &&
       (a.span.stop > b.span.stop || (a.span.stop == b.span.stop && first.id < second.id)))))

/-- The stored items that stay when a call sends the items `sent` and removes the ids
`remove`: those with no such id. `key` gives the id of an item. -/
private def kept {α : Type} (key : α → String) (stored sent : List α) (remove : List String) :
    List α :=
  stored.filter fun item =>
    !remove.contains (key item) && !sent.any fun other => key other == key item

/-- The stored reading with the sections of a call: the reading `sent`, and the ids `remove`
of the chains, of the units, of the answers and of the items of the map that the call
removes. An item of the call takes the place of the stored item with its id. The gist and the
thesis of the call take the place of the stored ones, if the call has them. A review of the
call takes the place of the stored review of its form. The record of the reader is that of
the call. -/
def merged (stored sent : Reading) (remove : List String := []) : Reading :=
  { reader := sent.reader
    chains := sortBy (fun first second => first.id < second.id)
      (kept (·.id) stored.chains sent.chains remove ++ sent.chains)
    units := sortBy unitBefore (kept (·.id) stored.units sent.units remove ++ sent.units)
    answers := sortBy (fun first second => first.1.isBefore second.1)
      (kept (·.1.toString) stored.answers sent.answers remove ++ sent.answers)
    map :=
      { props := sortBy (fun first second => first.id < second.id)
          (kept (·.id) stored.map.props sent.map.props remove ++ sent.map.props)
        steps := sortBy (fun first second => first.id < second.id)
          (kept (·.id) stored.map.steps sent.map.steps remove ++ sent.map.steps)
        attacks := sortBy (fun first second => first.id < second.id)
          (kept (·.id) stored.map.attacks sent.map.attacks remove ++ sent.map.attacks)
        thesis := sent.map.thesis <|> stored.map.thesis }
    forms := stored.forms.merged sent.forms
      (remove.filter fun id => !sent.map.props.any (·.id == id))
      (remove.filter fun id => !sent.map.steps.any (·.id == id))
    gist := sent.gist <|> stored.gist
    reviews := mergedReviews stored.reviews sent.reviews }

/-- The reading after a call: the stored reading, if the reader has one, with the sections
of the call. -/
def merge (stored : Option Reading) (sent : Reading) (remove : List String := []) : Reading :=
  (stored.getD { reader := sent.reader }).merged sent remove

end Reading

end Baroco.Read
