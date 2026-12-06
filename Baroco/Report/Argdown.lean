import Baroco.Read.Reading

/-!
# Argdown export

`report` with the format `argdown` renders the argument map of every reading
of a version as an Argdown document, for review in another tool. Argdown is a
plain-text syntax for arguments (argdown.org).

The document has one section per reader with a map. In a section:

* Every proposition is a statement with a title and the reader's gloss:
  `[b1 P1]: Each event has some cause.` The title includes the reader's name,
  because a title names one statement across the whole document.
* The thesis is the statement tagged `#thesis`.
* Every step is an argument in premise-conclusion form: the numbered
  premises, an inference line with the step's mode, and the conclusion. A
  step with no premises is an argument that supports its conclusion.
* Every attack is a relation under the attacking step: `->` to the
  conclusion of a step it rebuts, `->` to the premise it undermines, and
  `_>` to a step it undercuts.

A gloss is the reader's own text. It is flattened to one line, and a space is
put between consecutive slashes, because `//` starts a comment in Argdown.
-/

namespace Baroco.Report

open Baroco.Read

/-- Fits a reader's text on one line of an Argdown document: every line break and tab
becomes a space, and no two slashes are adjacent. -/
def argdownText (text : String) : String :=
  let flat := text.toList.map fun c => if c == '\n' || c == '\r' || c == '\t' then ' ' else c
  let spaced := flat.foldl (init := ([] : List Char)) fun done c =>
    if c == '/' && done.head? == some '/' then c :: ' ' :: done else c :: done
  String.ofList spaced.reverse

/-- Title of an item in a reader's map: the reader's name and the item's id. -/
private def titleOf (reader id : String) : String := s!"{reader} {id}"

/-- Blocks of an Argdown document for one reading's map; each block is a top-level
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

/-- Argdown document for the version `doc` with the readings `readings`: one section for
every reading with a map, in reading order. -/
def renderArgdown (doc : String) (readings : List Reading) : String :=
  let mapped := readings.filter fun reading => !reading.map.isEmpty
  let sections := mapped.flatMap fun reading =>
    s!"## Reader {reading.reader.id}" :: argdownBlocks reading
  let body :=
    if mapped.isEmpty then ["// No reading of this version has an argument map."] else sections
  "\n\n".intercalate (s!"# Argument maps of {doc}" :: body) ++ "\n"

end Baroco.Report
