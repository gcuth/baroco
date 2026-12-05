import Baroco.Read.Reading

/-!
# The argument maps of a version in Argdown syntax

`report` with the format `argdown` gives the argument map of each reading of
a version as an Argdown document, for a review in another tool (the
specification, section 13). Argdown is a plain-text syntax for arguments
(argdown.org).

The document has a section for each reader with a map. In a section:

* Each proposition is a statement with a title and the gloss of the reader:
  `[b1 P1]: Each event has some cause.` The title has the name of the reader,
  because a title is the name of one statement in the whole document.
* The thesis is the statement with the tag `#thesis`.
* Each step is an argument with a premise-conclusion structure: the premises
  with their numbers, an inference with the mode of the step, and the
  conclusion. A step with no premise is an argument that supports its
  conclusion.
* Each attack is a relation below the step that attacks: `->` to the
  conclusion of a step that it rebuts, `->` to the premise that it
  undermines, and `_>` to a step that it undercuts.

A gloss is the text of a reader. It goes to one line, and two slashes that
follow each other get a space between them: in Argdown, `//` starts a
comment.
-/

namespace Baroco.Report

open Baroco.Read

/-- A text of a reader for one line of an Argdown document: a space is in the place of each
line break and each tab, and two slashes do not follow each other. -/
def argdownText (text : String) : String :=
  let flat := text.toList.map fun c => if c == '\n' || c == '\r' || c == '\t' then ' ' else c
  let spaced := flat.foldl (init := ([] : List Char)) fun done c =>
    if c == '/' && done.head? == some '/' then c :: ' ' :: done else c :: done
  String.ofList spaced.reverse

/-- The title of an item of the map of a reader: the name of the reader and the id of the
item. -/
private def titleOf (reader id : String) : String := s!"{reader} {id}"

/-- The blocks of an Argdown document for the map of one reading: each block is a top-level
element. -/
def argdownBlocks (reading : Reading) : List String :=
  let reader := reading.reader.id
  let map := reading.map
  let statement (id : String) : String := s!"[{titleOf reader id}]"
  let argument (id : String) : String := s!"<{titleOf reader id}>"
  let props := map.props.map fun prop => s!"{statement prop.id}: {argdownText prop.gloss}"
  let thesis := map.thesis.toList.map fun id => s!"{statement id} #thesis"
  let steps := map.steps.flatMap fun step =>
    match step.prems with
    | [] => [s!"{argument step.id}\n    +> {statement step.concl}"]
    | prems =>
      let numbered := prems.zipIdx.map fun (prem, index) => s!"({index + 1}) {statement prem}"
      [argument step.id,
       "\n".intercalate (numbered ++ ["--", step.mode.name, "--",
         s!"({prems.length + 1}) {statement step.concl}"])]
  let attacks := map.steps.filterMap fun step =>
    match map.attacks.filter (·.src == step.id) with
    | [] => none
    | own =>
      some <| "\n".intercalate <| argument step.id :: own.map fun attack =>
        match attack.how, attack.on, map.step? attack.tgt with
        | .undercut, _, _ => s!"    _> {argument attack.tgt}"
        | .undermine, some premise, _ => s!"    -> {statement premise}"
        | .rebut, _, some target => s!"    -> {statement target.concl}"
        | _, _, _ => s!"    -> {argument attack.tgt}"
  props ++ thesis ++ steps ++ attacks

/-- The Argdown document for the version `doc` with the readings `readings`: a section for
each reading with a map, in the order of the readings. -/
def renderArgdown (doc : String) (readings : List Reading) : String :=
  let mapped := readings.filter fun reading => !reading.map.isEmpty
  let sections := mapped.flatMap fun reading =>
    s!"## Reader {reading.reader.id}" :: argdownBlocks reading
  let body :=
    if mapped.isEmpty then ["// No reading of this version has an argument map."] else sections
  "\n\n".intercalate (s!"# Argument maps of {doc}" :: body) ++ "\n"

end Baroco.Report
