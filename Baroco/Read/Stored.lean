import Baroco.Read.Reading

/-!
# A stored reading and the text that it reads

The workspace keeps a reading with a stamp for each paragraph that the
reading names: the SHA-256 of the text of the paragraph (the specification,
section 6.5). A reading names a paragraph if it has a unit, a mention or an
answer in it, or if an answer names words of it. A paragraph whose text has another stamp now is stale for the
reading, and so is a paragraph that the document does not have.

The items of a stale paragraph take no part in a check: its units, the
mentions of chains in it, the answers to its obligations and each answer
that names words of it. An item of another paragraph that names a removed
item goes too: a unit in the context of a removed supposition, an answer
that names a removed unit or a removed chain, and a gist whose thesis is
removed. A step of the map goes if its marker is the obligation of a removed
answer, or if its context is a removed unit, and an attack goes if one of its
steps is removed. A proposition is in no paragraph: it stays. So the part
that stays is a well-formed reading again. The removed answers leave their
obligations open, and the reader answers them again.

A form of layer L6 names the words of its lexical map. The form of a
proposition goes if one of these words is in a stale paragraph, or if the
words were in a unit that expresses the proposition and no such unit stays.
The signature stays.
-/

namespace Baroco.Read

open Baroco.Source
open Baroco.Oblig

/-- The paragraphs that a reading names: those of its units, of the mentions of its chains,
of its answers, of the words that its answers name and of the words of the lexical maps of
its forms, in the order of their numbers. The reading depends on the text of each of
them. -/
def Reading.namedParas (reading : Reading) : List ParaId :=
  let found :=
    reading.units.map (·.place.para) ++
    reading.chains.flatMap (·.mentions.map (·.para)) ++
    (reading.answers.flatMap fun (key, answer) =>
      key.para :: answer.bodies.flatMap (·.places.map (·.para))) ++
    reading.forms.namedParas
  sortBy (fun first second => first.number < second.number) found.eraseDups

/-- The units whose context is the root or one of the units, after each unit with no such
context is removed, and then each unit in the context of a removed unit. `fuel` is not
smaller than the number of units. -/
private def settled : Nat → List TextUnit → List TextUnit
  | 0, units => units
  | fuel + 1, units =>
    let ids := units.map (·.id)
    let kept := units.filter fun unit =>
      match unit.ctx with
      | .root => true
      | .within opener => ids.contains opener
    if kept.length == units.length then units else settled fuel kept

/-- The reading without the items of the paragraphs `stale`, and without each item that
names a removed item. A chain goes if each of its mentions is removed. A gist goes if its
thesis is removed. A step goes if the answer to its marker or the unit of its context is
removed, and an attack goes with each of its two steps. A form goes if a place of its
lexical map is removed, or if the place was in a unit that expresses the proposition and
is in no such unit now. The bridge premises of a step go with the step. -/
def Reading.without (reading : Reading) (stale : List ParaId) : Reading :=
  let gone (place : Place) : Bool := stale.contains place.para
  let chains := reading.chains.filterMap fun chain =>
    let mentions := chain.mentions.filter (!gone ·)
    if mentions.isEmpty && !chain.mentions.isEmpty then none else some { chain with mentions }
  let units := settled reading.units.length (reading.units.filter (!gone ·.place))
  let hasUnit (id : String) : Bool := units.any (·.id == id)
  let hasChain (id : String) : Bool := chains.any (·.id == id)
  let answers := reading.answers.filter fun (key, answer) =>
    !stale.contains key.para && answer.bodies.all fun body =>
      body.places.all (!gone ·) && body.units.all hasUnit && body.chains.all hasChain
  let steps := reading.map.steps.filter fun step =>
    step.marker.all (fun key => answers.any (·.1 == key)) &&
    (match step.ctx with
     | .root => true
     | .within opener => hasUnit opener)
  let hasStep (id : String) : Bool := steps.any (·.id == id)
  let expressedIn (some : List TextUnit) (prop : String) (place : Place) : Bool :=
    some.any fun unit => unit.props.contains prop && unit.place.para == place.para &&
      unit.place.span.start ≤ place.span.start && place.span.stop ≤ unit.place.span.stop
  let keeps (form : PropForm) : Bool := form.lex.all fun entry => entry.place.all fun place =>
    !gone place && (!expressedIn reading.units form.prop place || expressedIn units form.prop place)
  { reading with
    chains, units, answers
    forms := { reading.forms with
      props := reading.forms.props.filter keeps
      bridges := reading.forms.bridges.filter fun (step, _) =>
        hasStep step || !reading.map.steps.any (·.id == step) }
    map := { reading.map with
      steps
      attacks := reading.map.attacks.filter fun attack => hasStep attack.src && hasStep attack.tgt }
    gist := reading.gist.bind fun gist =>
      if gist.thesis.all hasUnit then
        some { gist with supports := gist.supports.filter hasUnit
                         unargued := gist.unargued.filter hasUnit }
      else none }

/-- A stored reading: a reading, and the stamp of each paragraph that it names. -/
structure Stored where
  /-- The reading. -/
  reading : Reading
  /-- For a paragraph, the SHA-256 of its text when the server stored the reading. -/
  stamps : List (ParaId × String)
  deriving DecidableEq, Repr

/-- A reading with the stamp of each paragraph that it names. `stampOf` gives the stamp of a
paragraph of the document. -/
def stamp (stampOf : ParaId → Option String) (reading : Reading) : Stored :=
  { reading, stamps := reading.namedParas.filterMap fun para => (stampOf para).map (para, ·) }

/-- The part of a stored reading that is current for a document, and the stale paragraphs. A
paragraph that the reading names is stale if the document has no such paragraph, or if its
stamp is not the stamp of the stored reading. -/
def Stored.current (stored : Stored) (stampOf : ParaId → Option String) :
    Reading × List ParaId :=
  let stale := stored.reading.namedParas.filter fun para =>
    match stampOf para, stored.stamps.lookup para with
    | some now, some before => now != before
    | _, _ => true
  (stored.reading.without stale, stale)

end Baroco.Read
