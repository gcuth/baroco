import Baroco.Arg.Map
import Baroco.Read.Forms
import Baroco.Read.Reader
import Baroco.Read.Review
import Baroco.Sort

/-!
# Readings

A reading is everything one reader says about the text of a version: chains
for the things the text refers to (layer L3), the discourse units and the
answers to the obligations (layer L4), the argument map (layer L5,
`Baroco/Arg/Map.lean`), the forms (layer L6), and a gist.

A chain is one thing together with the places where the text mentions it. A
unit is a stretch of words in one paragraph that does one thing: asserts,
supposes, defines, asks, and so on. A unit has a force, a holder and a
context, which is either the root or the supposition that opened it. A unit
can express propositions of the map.

A reader can send a reading over several calls. The server merges each call
into the stored reading by id: a chain, unit, answer, proposition, step or
attack in the call replaces the stored item with the same id, and the call's
gist and thesis replace the stored ones. A call can also name ids to remove.
Every section of the result is kept in a fixed order, so repeating a call
changes nothing.

A reader may read only part of a document. The reading covers the paragraphs
in which it has a unit or an answer (`scope`), and its checks ask for answers
only in those paragraphs.

Ids of chains, units and map items must be unique within a reading. The merge
does not enforce this: two items with the same id both stay, and a check
reports them.
-/

namespace Baroco.Read

open Baroco.Source
open Baroco.Oblig

/-- The kind of thing a chain is about. -/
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
  /-- A text or part of a text. -/
  | text
  /-- Anything that fits no other kind. -/
  | other
  deriving DecidableEq, Repr

namespace ChainKind

/-- Every kind. -/
def all : List ChainKind :=
  [.person, .group, .object, .place, .event, .abstract, .claim, .text, .other]

/-- Wire name of a kind. -/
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

/-- Parses a wire name into a kind. -/
def parse (name : String) : Option ChainKind := all.find? (·.name == name)

end ChainKind

/-- A chain: one thing and the places where the text mentions it. -/
structure Chain where
  /-- Id of the chain, such as `e1`. -/
  id : String
  /-- A short name for the thing, shown in reports. -/
  label : String
  /-- The kind of thing. -/
  kind : ChainKind
  /-- The mentions. -/
  mentions : List Place
  deriving DecidableEq, Repr

/-- What the words of a unit do. -/
inductive Force where
  /-- Say that something is so. -/
  | assert
  /-- Suppose something for the sake of argument. -/
  | suppose
  /-- Say what a term means. -/
  | define
  /-- Lay down how the text will use a term. -/
  | stipulate
  /-- Ask a question. -/
  | question
  /-- Tell the reader to do something. -/
  | direct
  /-- Say what the text will do later. -/
  | promise
  /-- Bring back something the text said earlier. -/
  | recall
  /-- Grant a point to an opponent. -/
  | concede
  /-- Say that something is not so. -/
  | deny
  /-- Present the view of another holder. -/
  | report
  /-- Give an example. -/
  | exemplify
  /-- Quote. -/
  | quote
  /-- Talk about the text itself. The wire name is `meta`. -/
  | metatext
  /-- Make an aside. -/
  | aside
  deriving DecidableEq, Repr

namespace Force

/-- Every force. -/
def all : List Force :=
  [.assert, .suppose, .define, .stipulate, .question, .direct, .promise, .recall, .concede,
   .deny, .report, .exemplify, .quote, .metatext, .aside]

/-- Wire name of a force. -/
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

/-- Parses a wire name into a force. -/
def parse (name : String) : Option Force := all.find? (·.name == name)

end Force

/-- A discourse unit: a stretch of words in one paragraph that does one thing. -/
structure TextUnit where
  /-- Id of the unit, such as `u1`. -/
  id : String
  /-- The words. -/
  place : Place
  /-- What the words do. -/
  force : Force
  /-- Who holds what the words say. -/
  holder : Holder
  /-- The context. -/
  ctx : Ctx
  /-- For a unit that reports a view: whether the author endorses it. -/
  endorse : Option Endorse := none
  /-- Ids of the map propositions that the unit expresses. -/
  props : List String := []
  deriving DecidableEq, Repr

/-- The gist of a text, as a reader sees it. -/
structure Gist where
  /-- The unit that states the thesis, if the reader can name one. -/
  thesis : Option String
  /-- The units that support the thesis. -/
  supports : List String
  /-- The units that the text puts forward without argument. -/
  unargued : List String
  deriving DecidableEq, Repr

/-- One reader's reading of a version. -/
structure Reading where
  /-- The reader's record. -/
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
  /-- Reviews of other readers' forms. -/
  reviews : List Review := []
  deriving DecidableEq, Repr

namespace Reading

/-- Ids of a reading's chains, units and map items. -/
def ids (reading : Reading) : List String :=
  reading.chains.map (·.id) ++ reading.units.map (·.id) ++ reading.map.ids

/-- Paragraphs that a reading covers, in numeric order: those in which it has a unit or an
answer to an obligation. In such a paragraph the reading must answer every obligation. A
chain mention or an answer's words in some other paragraph do not bring that paragraph into
scope. -/
def scope (reading : Reading) : List ParaId :=
  sortBy (fun first second => first.number < second.number)
    (reading.units.map (·.place.para) ++ reading.answers.map (·.1.para)).eraseDups

/-- Whether unit `first` comes before unit `second`: by paragraph, then by first word, then
longer unit first, then by id. -/
private def unitBefore (first second : TextUnit) : Bool :=
  let a := first.place
  let b := second.place
  a.para.number < b.para.number ||
  (a.para == b.para &&
    (a.span.start < b.span.start ||
     (a.span.start == b.span.start &&
       (a.span.stop > b.span.stop || (a.span.stop == b.span.stop && first.id < second.id)))))

/-- Stored items that survive a call: those whose id is neither sent again in `sent` nor
listed in `remove`. `key` returns the id of an item. -/
private def kept {α : Type} (key : α → String) (stored sent : List α) (remove : List String) :
    List α :=
  stored.filter fun item =>
    !remove.contains (key item) && !sent.any fun other => key other == key item

/-- Merges a call into the stored reading. `sent` holds the call's sections, and `remove` the
ids of chains, units, answers and map items that the call removes. An item in the call
replaces the stored item with the same id. The call's gist and thesis replace the stored ones
if the call has them. A review in the call replaces the stored review of the same form. The
reader's record comes from the call. -/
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

/-- The reading after a call: the call merged into the reader's stored reading, or into an
empty one if the reader has none yet. -/
def merge (stored : Option Reading) (sent : Reading) (remove : List String := []) : Reading :=
  (stored.getD { reader := sent.reader }).merged sent remove

end Reading

end Baroco.Read
