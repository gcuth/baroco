import Baroco.Oblig.Kind

/-!
# The answers of a reading

A reading answers an obligation with an answer of the form of its kind (the
specification, section 8.2), or with a reason from the closed list of the
kind. This module has the forms.

* `REF`: the word is a mention of a chain; or it is bound by an antecedent;
  or it is an expletive; or it points at a part of the discourse; or it is
  generic.
* `CONN`: an inference from premise units to a conclusion unit, with its
  mode; or one of the other relations, from one unit or more to a unit; or
  no relation. A side of a relation that is not an inference can be some
  words, because a clause of a conditional is frequently no unit.
* `ATTR`: the holder of the view, the words to which the view extends, and
  the endorsement of the author.
* `STANCE`: the units that support the marked claim. An empty list says that
  nothing in the text supports it.
* `QUEST`: a real question, with the unit that answers it if there is one;
  or a rhetorical question, with the unit that it asserts.
* `PROM`: what is promised, and the unit that delivers it. The delivery can
  be outside the text, or missing.
* `BACK`: the unit or the words that the reference points at, if the reader
  found them.
* `SCOPE`: an order of scope-bearing items of the sentence, from the item
  with the widest scope to the item with the narrowest. The answer names an
  item by its first word.
* `MODAL`: the kind of modality of the word.
* `QUANT`: how many things the word speaks of, and of which domain.
* `NEGC`: the unit that puts forward the claim that the text denies, if a
  unit of the text does.
* `TERM`: the unit that defines the term; or the term is background, which
  means that the text takes it as known; or one of the senses that the
  lexicon gives to the term.
* `DEF`: what makes the noun phrase definite: there is exactly one such
  thing; or an earlier part of the text brings the thing with it, as `a
  house` brings `the door`; or the reader knows the thing.
* `CMP`: the standard of the comparison: the words of the text that name
  it, or a gloss of the reader if the text does not name it.
* `EX`: the unit with the general claim that the example is an instance of,
  if a unit of the text has this claim.
* `QUOTE`: the source of the quoted words by its citation key, if the text
  names a source.
* `CITE`: the unit with the claim that the citation supports, if a unit of
  the text has this claim.

The kind `UNIT` has no form here: the units of the reading answer it.

An answer can have alternatives: other answers that a careful reader could
give. An alternative is `live` or `remote`. For a reference, the alternatives
are the rival referents of the specification.
-/

namespace Baroco.Read

open Baroco.Source
open Baroco.Oblig

/-- What makes a noun phrase definite. -/
inductive Definiteness where
  /-- The phrase presupposes that there is exactly one such thing. -/
  | unique
  /-- Some earlier words of the text bring the thing with them: the anchor. -/
  | bridging (anchor : Place)
  /-- The reader knows the thing before the text names it. -/
  | familiar
  deriving DecidableEq, Repr

/-- The name on the wire of what makes a noun phrase definite. -/
def Definiteness.name : Definiteness → String
  | .unique => "unique"
  | .bridging _ => "bridging"
  | .familiar => "familiar"

/-- The standard of a comparison: what the text compares a thing with. -/
inductive Standard where
  /-- Some words of the text name the standard. -/
  | words (place : Place)
  /-- No words of the text name the standard: the reader gives it in some words. -/
  | gloss (text : String)
  deriving DecidableEq, Repr

/-- The status of an alternative. -/
inductive Status where
  /-- A careful reader could take the text in this way. -/
  | live
  /-- The reading is possible and not probable. -/
  | remote
  deriving DecidableEq, Repr

namespace Status

/-- Each status. -/
def all : List Status := [.live, .remote]

/-- The name of a status on the wire. -/
def name : Status → String
  | .live => "live"
  | .remote => "remote"

/-- The status with the name `name`. -/
def parse (name : String) : Option Status := all.find? (·.name == name)

end Status

/-- The mode of an inference. -/
inductive Mode where
  /-- The text presents the conclusion as following of necessity. -/
  | deductive
  /-- The text presents support. -/
  | defeasible
  deriving DecidableEq, Repr

namespace Mode

/-- Each mode. -/
def all : List Mode := [.deductive, .defeasible]

/-- The name of a mode on the wire. -/
def name : Mode → String
  | .deductive => "deductive"
  | .defeasible => "defeasible"

/-- The mode with the name `name`. -/
def parse (name : String) : Option Mode := all.find? (·.name == name)

end Mode

/-- Who holds what some words say. -/
inductive Holder where
  /-- The author of the text. -/
  | author
  /-- The reader whom the text addresses. -/
  | reader
  /-- Nobody: the text supposes that somebody holds it. -/
  | hypothetical
  /-- People in general. -/
  | common
  /-- An opponent or a source, by its id. The id of a source is its citation key. -/
  | named (id : String)
  deriving DecidableEq, Repr

namespace Holder

/-- The holders that are words of the closed list. Each other name is an id. -/
def words : List Holder := [.author, .reader, .hypothetical, .common]

/-- The name of a holder on the wire. -/
def name : Holder → String
  | .author => "author"
  | .reader => "reader"
  | .hypothetical => "hypothetical"
  | .common => "common"
  | .named id => id

/-- The holder with the name `name`: a word of the closed list, or an id. -/
def parse (name : String) : Holder := (words.find? (·.name == name)).getD (.named name)

end Holder

/-- Does the author endorse a view that the text reports? -/
inductive Endorse where
  /-- The author endorses the view. -/
  | yes
  /-- The author rejects the view. -/
  | no
  /-- The author reports the view and takes no side. -/
  | neutral
  /-- The text does not show the position of the author. -/
  | unclear
  deriving DecidableEq, Repr

namespace Endorse

/-- Each value. -/
def all : List Endorse := [.yes, .no, .neutral, .unclear]

/-- The name of a value on the wire. -/
def name : Endorse → String
  | .yes => "yes"
  | .no => "no"
  | .neutral => "neutral"
  | .unclear => "unclear"

/-- The value with the name `name`. -/
def parse (name : String) : Option Endorse := all.find? (·.name == name)

end Endorse

/-- What an answer points at: a unit of the reading, or some words. -/
inductive Target where
  /-- A unit, by its id. -/
  | unit (id : String)
  /-- Some words. -/
  | words (place : Place)
  deriving DecidableEq, Repr

/-- How a word refers. -/
inductive Referent where
  /-- The word is a mention of a chain of the reading. -/
  | chain (id : String)
  /-- A quantifier phrase binds the word: the antecedent is the words of the phrase. -/
  | bound (ante : Place)
  /-- The word refers to nothing: `it` in `it follows that`. -/
  | expletive
  /-- The word points at a part of the discourse: the words of that part. -/
  | discourse (range : Place)
  /-- The word refers to no one thing: `one` for people in general. -/
  | generic
  deriving DecidableEq, Repr

/-- The name on the wire of the way in which a word refers. -/
def Referent.name : Referent → String
  | .chain _ => "chain"
  | .bound _ => "bound"
  | .expletive => "expletive"
  | .discourse _ => "discourse"
  | .generic => "generic"

/-- Where the text delivers what it promises. -/
inductive Delivery where
  /-- A unit of the reading delivers it. -/
  | unit (id : String)
  /-- The text delivers it outside the paragraphs of the document. -/
  | outside
  /-- The reader found no delivery. -/
  | missing
  deriving DecidableEq, Repr

/-- The kind of modality of a modal word. -/
inductive Modality where
  /-- What is so, for all that the speaker knows: `the key must be in the car`. -/
  | epistemic
  /-- What a rule or a duty requires or permits: `a judge must give reasons`. -/
  | deontic
  /-- What is necessary or possible in itself: `a square must have four sides`. -/
  | alethic
  /-- What somebody or something is able to do: `the engine can run on gas`. -/
  | ability
  /-- A modality that is none of these. -/
  | other
  deriving DecidableEq, Repr

namespace Modality

/-- Each kind of modality. -/
def all : List Modality := [.epistemic, .deontic, .alethic, .ability, .other]

/-- The name of a kind of modality on the wire. -/
def name : Modality → String
  | .epistemic => "epistemic"
  | .deontic => "deontic"
  | .alethic => "alethic"
  | .ability => "ability"
  | .other => "other"

/-- The kind of modality with the name `name`. -/
def parse (name : String) : Option Modality := all.find? (·.name == name)

end Modality

/-- How many things of its domain a quantifier speaks of. -/
inductive Quantity where
  /-- Each thing of the domain, with no exception. The name on the wire is `all`. -/
  | every
  /-- More than half of the things of the domain. -/
  | most
  /-- The normal things of the domain: the claim permits exceptions. -/
  | typical
  /-- One thing of the domain at least. The name on the wire is `some`. -/
  | atLeastOne
  /-- The kind as a whole, and not its members: `dinosaurs are extinct`. -/
  | kind
  deriving DecidableEq, Repr

namespace Quantity

/-- Each force of a quantifier. -/
def all : List Quantity := [.every, .most, .typical, .atLeastOne, .kind]

/-- The name of a force on the wire. -/
def name : Quantity → String
  | .every => "all"
  | .most => "most"
  | .typical => "typical"
  | .atLeastOne => "some"
  | .kind => "kind"

/-- The force with the name `name`. -/
def parse (name : String) : Option Quantity := all.find? (·.name == name)

end Quantity

/-- The body of an answer: an answer of the form of one kind, with no alternative. -/
inductive Body where
  /-- `REF`: how the word refers. The antecedent of a cataphoric reference comes after the
  word. -/
  | reference (referent : Referent) (cataphoric : Bool := false)
  /-- `CONN`: the text offers the premise units as reasons to accept the conclusion unit. -/
  | inference (premises : List String) (conclusion : String) (mode : Mode)
  /-- `CONN`: a relation that is no inference, from one side or more to a side. -/
  | relation (link : Link) (source : List Target) (target : Target)
  /-- `CONN`: the word signals no relation between units here. -/
  | unrelated
  /-- `ATTR`: whose view the words introduce, how far the view extends, and the endorsement
  of the author. -/
  | attribution (holder : Holder) (extent : Place) (endorse : Endorse)
  /-- `STANCE`: the units that support the marked claim. -/
  | support (units : List String)
  /-- `QUEST`: a real question, with the unit that answers it. -/
  | question (answer : Option String)
  /-- `QUEST`: a rhetorical question, with the unit that it asserts. -/
  | rhetorical (asserts : String)
  /-- `PROM`: what the text promises, and where it delivers it. -/
  | promise (gloss : String) (delivered : Delivery)
  /-- `BACK`: what the reference points at. -/
  | pointer (target : Option Target)
  /-- `SCOPE`: scope-bearing items of the sentence by their first words, from the item with
  the widest scope to the item with the narrowest. -/
  | order (words : List Nat)
  /-- `MODAL`: the kind of modality of the word. -/
  | modality (which : Modality)
  /-- `QUANT`: how many things the word speaks of, and the domain of these things in the
  words of the reader. -/
  | quantity (force : Quantity) (domain : String)
  /-- `NEGC`: the unit that puts forward the claim that the text denies. With no unit, nobody
  puts the claim forward in the text. -/
  | denial (claim : Option String)
  /-- `TERM`: the unit that defines the term in the sense of this use. -/
  | defined (unit : String)
  /-- `TERM`: the text takes the term as known, and no unit of the text defines it. -/
  | background
  /-- `TERM`: one of the senses that the lexicon gives to the term, by its id. -/
  | sense (id : String)
  /-- `DEF`: what makes the noun phrase definite. -/
  | definite (how : Definiteness)
  /-- `CMP`: the standard of the comparison. -/
  | compared (standard : Standard)
  /-- `EX`: the unit with the general claim that the example is an instance of. With no unit,
  no unit of the text has this claim. -/
  | instanceOf (general : Option String)
  /-- `QUOTE`: the source of the quoted words, by its citation key. With no key, the text
  names no source for the words. -/
  | quoted (source : Option String)
  /-- `CITE`: the unit with the claim that the citation supports. With no unit, the citation
  supports no claim of the text. -/
  | cited (claim : Option String)
  /-- `RANGE`: the scale that joins the two ends of the range, in the words of the reader.
  With no scale, the two ends are two things and no range. -/
  | range (scale : Option String)
  deriving DecidableEq, Repr

/-- The kind of obligation that a body answers. -/
def Body.kind : Body → Kind
  | .reference .. => .ref
  | .inference .. | .relation .. | .unrelated => .conn
  | .attribution .. => .attr
  | .support _ => .stance
  | .question _ | .rhetorical _ => .quest
  | .promise .. => .prom
  | .pointer _ => .back
  | .order _ => .scope
  | .modality _ => .modal
  | .quantity .. => .quant
  | .denial _ => .negc
  | .defined _ | .background | .sense _ => .term
  | .definite _ => .definite
  | .compared _ => .cmp
  | .instanceOf _ => .ex
  | .quoted _ => .quote
  | .cited _ => .cite
  | .range _ => .range

/-- The units that a side of a relation names. -/
private def unitOf : Target → List String
  | .unit id => [id]
  | .words _ => []

/-- The words that a side of a relation names. -/
private def wordsOf : Target → List Place
  | .unit _ => []
  | .words place => [place]

namespace Body

/-- The ids of the units that a body names. -/
def units : Body → List String
  | .inference premises conclusion _ => premises ++ [conclusion]
  | .relation _ source target => source.flatMap unitOf ++ unitOf target
  | .support units => units
  | .question answer => answer.toList
  | .rhetorical asserts => [asserts]
  | .promise _ (.unit id) => [id]
  | .pointer (some target) => unitOf target
  | .denial claim => claim.toList
  | .defined unit => [unit]
  | .instanceOf general => general.toList
  | .cited claim => claim.toList
  | .reference .. | .unrelated | .attribution .. | .promise .. | .pointer none | .order _
  | .modality _ | .quantity .. | .background | .sense _ | .definite _ | .compared _
  | .quoted _ | .range _ => []

/-- The ids of the chains that a body names. -/
def chains : Body → List String
  | .reference (.chain id) _ => [id]
  | _ => []

/-- The places that a body names. -/
def places : Body → List Place
  | .reference (.bound ante) _ => [ante]
  | .reference (.discourse words) _ => [words]
  | .relation _ source target => source.flatMap wordsOf ++ wordsOf target
  | .attribution _ extent _ => [extent]
  | .pointer (some target) => wordsOf target
  | .definite (.bridging anchor) => [anchor]
  | .compared (.words place) => [place]
  | .reference .. | .inference .. | .unrelated | .support _ | .question _ | .rhetorical _
  | .promise .. | .pointer none | .order _ | .modality _ | .quantity .. | .denial _
  | .defined _ | .background | .sense _ | .definite .unique | .definite .familiar
  | .compared (.gloss _) | .instanceOf _ | .quoted _ | .cited _ | .range _ => []

end Body

/-- An alternative: another answer that a careful reader could give. -/
structure Alt where
  /-- The other answer. -/
  body : Body
  /-- How probable the other answer is. -/
  status : Status
  /-- Why the reader names it. -/
  why : String := ""
  deriving DecidableEq, Repr

/-- The answer of a reading to an obligation. -/
inductive Answer where
  /-- The question does not apply, for a reason of the closed list of the kind. -/
  | na (reason : NaReason)
  /-- An answer, with the alternatives that the reader names. -/
  | given (body : Body) (alts : List Alt := [])
  deriving DecidableEq, Repr

namespace Answer

/-- The body of an answer, if the answer gives one. -/
def body : Answer → Option Body
  | .na _ => none
  | .given found _ => some found

/-- The alternatives of an answer. -/
def alternatives : Answer → List Alt
  | .na _ => []
  | .given _ alts => alts

/-- Each body of an answer: its own body, and the body of each alternative. -/
def bodies (answer : Answer) : List Body :=
  answer.body.toList ++ answer.alternatives.map (·.body)

end Answer

end Baroco.Read
