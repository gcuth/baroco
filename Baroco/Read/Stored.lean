import Baroco.Read.Reading

/-!
# Stored readings and staleness

The workspace stores a reading with a stamp for every paragraph the reading
names: the SHA-256 of the paragraph's text. A reading names a paragraph if it
has a unit, a mention or an answer there, or if an answer or the lexical map
of a form names words in it.
A named paragraph is stale for the reading if its text now has a different
stamp, or if the document no longer has it.

Items in a stale paragraph take no part in any check: its units, the chain
mentions in it, the answers to its obligations, and every answer that names
words in it. Items elsewhere that depend on a removed item go too: a unit in
the context of a removed supposition, an answer that names a removed unit or
chain, and a gist whose thesis is removed. A step goes if its marker is the
obligation of a removed answer or its context is a removed unit, and an
attack goes if either of its steps does. Propositions belong to no paragraph,
so they stay. What remains is again a well-formed reading. The removed
answers leave their obligations open for the reader to answer again.

A form in layer L6 names the words of its lexical map. A proposition's form
goes if any of those words lies in a stale paragraph, or if the words lay in a
unit that expresses the proposition and no such unit remains. The signature
stays.
-/

namespace Baroco.Read

open Baroco.Source
open Baroco.Oblig

/-- Paragraphs that a reading names, in numeric order: those of its units, chain mentions and
answers, of the words its answers name, and of the words in the lexical maps of its forms.
The reading depends on the text of each of them. -/
def Reading.namedParas (reading : Reading) : List ParaId :=
  let found :=
    reading.units.map (·.place.para) ++
    reading.chains.flatMap (·.mentions.map (·.para)) ++
    (reading.answers.flatMap fun (key, answer) =>
      key.para :: answer.bodies.flatMap (·.places.map (·.para))) ++
    reading.forms.namedParas
  sortBy (fun first second => first.number < second.number) found.eraseDups

/-- Repeatedly drops every unit whose context is a unit no longer in the list, until each
remaining unit is in the root context or in the context of a remaining unit. `fuel` must be
at least the number of units. -/
private def settled : Nat → List TextUnit → List TextUnit
  | 0, units => units
  | fuel + 1, units =>
    let ids := units.map (·.id)
    let kept := units.filter fun unit =>
      match unit.ctx with
      | .root => true
      | .within opener => ids.contains opener
    if kept.length == units.length then units else settled fuel kept

/-- Removes from a reading the items in the `stale` paragraphs, and every item that names a
removed item. A chain goes if all its mentions go. A gist goes if its thesis goes. A step
goes if the answer to its marker or the unit of its context goes, and an attack goes with
either of its steps. A form goes if a place in its lexical map goes, or if the place lay in
a unit that expresses the proposition and now lies in no such unit. The bridge premises of
a step go with the step. -/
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

/-- A reading as stored, with the stamp of every paragraph it names. -/
structure Stored where
  /-- The reading. -/
  reading : Reading
  /-- For each named paragraph, the SHA-256 of its text when the server stored the
  reading. -/
  stamps : List (ParaId × String)
  deriving DecidableEq, Repr

/-- Stamps every paragraph a reading names. `stampOf` returns the stamp of a paragraph of the
document. -/
def stamp (stampOf : ParaId → Option String) (reading : Reading) : Stored :=
  { reading, stamps := reading.namedParas.filterMap fun para => (stampOf para).map (para, ·) }

/-- Splits a stored reading into the part that is current for a document and the list of
stale paragraphs. A named paragraph is stale if the document lacks it, or if its stamp
differs from the stored one. -/
def Stored.current (stored : Stored) (stampOf : ParaId → Option String) :
    Reading × List ParaId :=
  let stale := stored.reading.namedParas.filter fun para =>
    match stampOf para, stored.stamps.lookup para with
    | some now, some before => now != before
    | _, _ => true
  (stored.reading.without stale, stale)

end Baroco.Read
