import Baroco.Oblig.Kind

/-!
# Answers

A reading answers an obligation either with an answer in the shape that the
obligation's kind requires, or with a reason from that kind's closed list of
reasons for no answer. This module defines those shapes:

* `REF`: the word mentions a chain, is bound by an antecedent, is an
  expletive, points at a stretch of discourse, or is generic.
* `CONN`: an inference from premise units to a conclusion unit, with its
  mode; one of the other relations, from one or more units to a unit; or no
  relation. A side of a non-inference relation can be plain words, because a
  clause of a conditional is often not a unit.
* `ATTR`: the holder of the view, the words the view extends over, and
  whether the author endorses it.
* `STANCE`: the units that support the marked claim. An empty list means
  nothing in the text supports it.
* `QUEST`: a real question, with the unit that answers it if there is one;
  or a rhetorical question, with the unit it asserts.
* `PROM`: what is promised and the unit that delivers it. The delivery can
  lie outside the text, or be missing.
* `BACK`: the unit or words the reference points at, if the reader found
  them.
* `SCOPE`: the scope-bearing items of the sentence ordered from widest to
  narrowest scope, each named by its first word.
* `MODAL`: the kind of modality of the word.
* `QUANT`: how many things the word speaks of, and over which domain.
* `NEGC`: the unit that puts forward the claim the text denies, if one does.
* `TERM`: the unit that defines the term; or the term is background, meaning
  the text takes it as known; or one of the senses the lexicon gives it.
* `DEF`: what makes the noun phrase definite: there is exactly one such
  thing; an earlier part of the text brings the thing with it, as `a house`
  brings `the door`; or the reader already knows the thing.
* `CMP`: the standard of comparison: the words of the text that name it, or
  the reader's gloss if the text does not name it.
* `EX`: the unit with the general claim that the example instances, if a unit
  makes that claim.
* `QUOTE`: the citation key of the source of the quoted words, if the text
  names a source.
* `CITE`: the unit with the claim that the citation supports, if a unit makes
  that claim.
* `RANGE`: the scale that joins the two ends of the range, if there is one.

The kind `UNIT` has no shape here: the reading's units answer it.

An answer can have alternatives: other answers that a careful reader could
give. An alternative is `live` or `remote`. For a reference, the alternatives
are the rival referents.
-/

namespace Baroco.Read

open Baroco.Source
open Baroco.Oblig

/-- What makes a noun phrase definite. -/
inductive Definiteness where
  /-- The phrase presupposes that there is exactly one such thing. -/
  | unique
  /-- Earlier words of the text, the anchor, bring the thing with them. -/
  | bridging (anchor : Place)
  /-- The reader knows the thing before the text names it. -/
  | familiar
  deriving DecidableEq, Repr

/-- Wire name of what makes a noun phrase definite. -/
def Definiteness.name : Definiteness → String
  | .unique => "unique"
  | .bridging _ => "bridging"
  | .familiar => "familiar"

/-- The standard of a comparison: what the text compares a thing with. -/
inductive Standard where
  /-- Words of the text name the standard. -/
  | words (place : Place)
  /-- No words of the text name the standard, so the reader states it. -/
  | gloss (text : String)
  deriving DecidableEq, Repr

/-- The status of an alternative. -/
inductive Status where
  /-- A careful reader could take the text this way. -/
  | live
  /-- Possible but unlikely. -/
  | remote
  deriving DecidableEq, Repr

namespace Status

/-- Every status. -/
def all : List Status := [.live, .remote]

/-- Wire name of a status. -/
def name : Status → String
  | .live => "live"
  | .remote => "remote"

/-- Parses a wire name into a status. -/
def parse (name : String) : Option Status := all.find? (·.name == name)

end Status

/-- The mode of an inference. -/
inductive Mode where
  /-- The text presents the conclusion as following of necessity. -/
  | deductive
  /-- The text presents the premises as support. -/
  | defeasible
  deriving DecidableEq, Repr

namespace Mode

/-- Every mode. -/
def all : List Mode := [.deductive, .defeasible]

/-- Wire name of a mode. -/
def name : Mode → String
  | .deductive => "deductive"
  | .defeasible => "defeasible"

/-- Parses a wire name into a mode. -/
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
  /-- An opponent or a source, by id. A source's id is its citation key. -/
  | named (id : String)
  deriving DecidableEq, Repr

namespace Holder

/-- The holders with reserved names. Any other name is an id. -/
def words : List Holder := [.author, .reader, .hypothetical, .common]

/-- Wire name of a holder. -/
def name : Holder → String
  | .author => "author"
  | .reader => "reader"
  | .hypothetical => "hypothetical"
  | .common => "common"
  | .named id => id

/-- Parses a wire name into a holder: a reserved name, otherwise an id. -/
def parse (name : String) : Holder := (words.find? (·.name == name)).getD (.named name)

end Holder

/-- Whether the author endorses a view that the text reports. -/
inductive Endorse where
  /-- The author endorses the view. -/
  | yes
  /-- The author rejects the view. -/
  | no
  /-- The author reports the view without taking a side. -/
  | neutral
  /-- The text does not show the author's position. -/
  | unclear
  deriving DecidableEq, Repr

namespace Endorse

/-- Every value. -/
def all : List Endorse := [.yes, .no, .neutral, .unclear]

/-- Wire name of a value. -/
def name : Endorse → String
  | .yes => "yes"
  | .no => "no"
  | .neutral => "neutral"
  | .unclear => "unclear"

/-- Parses a wire name into a value. -/
def parse (name : String) : Option Endorse := all.find? (·.name == name)

end Endorse

/-- What an answer points at: a unit of the reading, or some words. -/
inductive Target where
  /-- A unit, by id. -/
  | unit (id : String)
  /-- Some words. -/
  | words (place : Place)
  deriving DecidableEq, Repr

/-- How a word refers. -/
inductive Referent where
  /-- The word mentions a chain of the reading. -/
  | chain (id : String)
  /-- A quantifier phrase binds the word; the antecedent is the words of the phrase. -/
  | bound (ante : Place)
  /-- The word refers to nothing: `it` in `it follows that`. -/
  | expletive
  /-- The word points at a stretch of discourse, given by its words. -/
  | discourse (range : Place)
  /-- The word refers to no single thing: `one` for people in general. -/
  | generic
  deriving DecidableEq, Repr

/-- Wire name of the way a word refers. -/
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
  /-- What is so, for all the speaker knows: `the key must be in the car`. -/
  | epistemic
  /-- What a rule or duty requires or permits: `a judge must give reasons`. -/
  | deontic
  /-- What is necessary or possible in itself: `a square must have four sides`. -/
  | alethic
  /-- What someone or something is able to do: `the engine can run on gas`. -/
  | ability
  /-- Any other modality. -/
  | other
  deriving DecidableEq, Repr

namespace Modality

/-- Every kind of modality. -/
def all : List Modality := [.epistemic, .deontic, .alethic, .ability, .other]

/-- Wire name of a kind of modality. -/
def name : Modality → String
  | .epistemic => "epistemic"
  | .deontic => "deontic"
  | .alethic => "alethic"
  | .ability => "ability"
  | .other => "other"

/-- Parses a wire name into a kind of modality. -/
def parse (name : String) : Option Modality := all.find? (·.name == name)

end Modality

/-- How many things in its domain a quantifier speaks of. -/
inductive Quantity where
  /-- Every thing in the domain, without exception. The wire name is `all`. -/
  | every
  /-- More than half of the things in the domain. -/
  | most
  /-- The normal things in the domain; the claim allows exceptions. -/
  | typical
  /-- At least one thing in the domain. The wire name is `some`. -/
  | atLeastOne
  /-- The kind as a whole rather than its members: `dinosaurs are extinct`. -/
  | kind
  deriving DecidableEq, Repr

namespace Quantity

/-- Every quantifier force. -/
def all : List Quantity := [.every, .most, .typical, .atLeastOne, .kind]

/-- Wire name of a quantifier force. -/
def name : Quantity → String
  | .every => "all"
  | .most => "most"
  | .typical => "typical"
  | .atLeastOne => "some"
  | .kind => "kind"

/-- Parses a wire name into a quantifier force. -/
def parse (name : String) : Option Quantity := all.find? (·.name == name)

end Quantity

/-- The body of an answer: an answer in the shape of one kind, without alternatives. -/
inductive Body where
  /-- `REF`: how the word refers. A cataphoric reference has its antecedent after the
  word. -/
  | reference (referent : Referent) (cataphoric : Bool := false)
  /-- `CONN`: the text offers the premise units as reasons to accept the conclusion unit. -/
  | inference (premises : List String) (conclusion : String) (mode : Mode)
  /-- `CONN`: a relation other than inference, from one or more sides to a side. -/
  | relation (link : Link) (source : List Target) (target : Target)
  /-- `CONN`: here the word signals no relation between units. -/
  | unrelated
  /-- `ATTR`: whose view the words introduce, how far the view extends, and whether the
  author endorses it. -/
  | attribution (holder : Holder) (extent : Place) (endorse : Endorse)
  /-- `STANCE`: the units that support the marked claim. -/
  | support (units : List String)
  /-- `QUEST`: a real question, with the unit that answers it. -/
  | question (answer : Option String)
  /-- `QUEST`: a rhetorical question, with the unit it asserts. -/
  | rhetorical (asserts : String)
  /-- `PROM`: what the text promises, and where it delivers it. -/
  | promise (gloss : String) (delivered : Delivery)
  /-- `BACK`: what the reference points at. -/
  | pointer (target : Option Target)
  /-- `SCOPE`: the scope-bearing items of the sentence, each by its first word, from widest
  to narrowest scope. -/
  | order (words : List Nat)
  /-- `MODAL`: the kind of modality of the word. -/
  | modality (which : Modality)
  /-- `QUANT`: how many things the word speaks of, and their domain in the reader's
  words. -/
  | quantity (force : Quantity) (domain : String)
  /-- `NEGC`: the unit that puts forward the claim the text denies. Without a unit, nobody in
  the text puts the claim forward. -/
  | denial (claim : Option String)
  /-- `TERM`: the unit that defines the term in the sense used here. -/
  | defined (unit : String)
  /-- `TERM`: the text takes the term as known, and no unit defines it. -/
  | background
  /-- `TERM`: one of the senses the lexicon gives the term, by id. -/
  | sense (id : String)
  /-- `DEF`: what makes the noun phrase definite. -/
  | definite (how : Definiteness)
  /-- `CMP`: the standard of comparison. -/
  | compared (standard : Standard)
  /-- `EX`: the unit with the general claim that the example instances. Without a unit, no
  unit of the text makes that claim. -/
  | instanceOf (general : Option String)
  /-- `QUOTE`: the citation key of the source of the quoted words. Without a key, the text
  names no source. -/
  | quoted (source : Option String)
  /-- `CITE`: the unit with the claim that the citation supports. Without a unit, the citation
  supports no claim of the text. -/
  | cited (claim : Option String)
  /-- `RANGE`: the scale that joins the two ends of the range, in the reader's words. Without
  a scale, the ends are two separate things and not a range. -/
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

/-- The unit that a side of a relation names, if any. -/
private def unitOf : Target → List String
  | .unit id => [id]
  | .words _ => []

/-- The words that a side of a relation names, if any. -/
private def wordsOf : Target → List Place
  | .unit _ => []
  | .words place => [place]

namespace Body

/-- Ids of the units that a body names. -/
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

/-- Ids of the chains that a body names. -/
def chains : Body → List String
  | .reference (.chain id) _ => [id]
  | _ => []

/-- Places that a body names. -/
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
  /-- Why the reader mentions it. -/
  why : String := ""
  deriving DecidableEq, Repr

/-- A reading's answer to an obligation. -/
inductive Answer where
  /-- The question does not apply, for a reason from the kind's closed list. -/
  | na (reason : NaReason)
  /-- An answer, with any alternatives the reader names. -/
  | given (body : Body) (alts : List Alt := [])
  deriving DecidableEq, Repr

namespace Answer

/-- The body of an answer, if it gives one. -/
def body : Answer → Option Body
  | .na _ => none
  | .given found _ => some found

/-- The alternatives of an answer. -/
def alternatives : Answer → List Alt
  | .na _ => []
  | .given _ alts => alts

/-- Every body in an answer: its own body first, then that of each alternative. -/
def bodies (answer : Answer) : List Body :=
  answer.body.toList ++ answer.alternatives.map (·.body)

end Answer

end Baroco.Read
