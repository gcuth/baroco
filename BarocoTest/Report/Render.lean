import Baroco.Report.Render

/-!
# Tests for `Baroco.Report.Render`

The golden tests in `fixtures/golden/report` compare whole reports. These
tests look at the parts that the style rules of this build cannot yet reach:
findings below the lowest severity, findings about the document, and a rule
that did not run.
-/

namespace BarocoTest.Report.Render

open Baroco
open Baroco.Source
open Baroco.Style
open Baroco.Report
open Baroco.Wire

/-- The blocks of a source with one paragraph. -/
def blocks : List Block := segment "One two three.".toList

/-- A finding with the id `id`, the severity `severity` and the place `place`. -/
def entry (id : Nat) (severity : Baroco.Report.Severity) (place : Option Place)
    (status : Status := .open) : Entry :=
  { finding := { check := "STY-W02", severity, place, message := s!"Message {id}." },
    id, status, blame := .open, isNew := false }

/-- A rule that needs a syntax annotation. -/
def needsSyntax : Rule :=
  { id := "STY-S10", title := "Agentless passives", needs := [.syntax], severity := .warn,
    repairs := [], detect := fun _ => [] }

/-- The waivers of the source of the report: for a rule with two hits in the paragraph, for
a rule that is off, for a rule that does not run, and for a rule that is not in a pack. -/
def waivers : List SourceWaiver :=
  [{ rule := "STY-W02", reason := "it is a term", target := ⟨1⟩ },
   { rule := "STY-W08", reason := "the rule is off", target := ⟨1⟩ },
   { rule := "STY-S10", reason := "the rule needs a layer", target := ⟨1⟩ },
   { rule := "STY-F01", reason := "of the title", target := ⟨1⟩ },
   { rule := "STY-W02", reason := "no such block", target := ⟨2⟩ }]

/-- A report with an error and a note in the paragraph, and a warning about the document. -/
def content (floor : Baroco.Report.Severity) : Content :=
  { doc := "doc-0000@v001", version := "1.2.3", sha := "00", blocks,
    entries := [entry 1 .error (some ⟨⟨1⟩, ⟨0, 1⟩⟩), entry 2 .note (some ⟨⟨1⟩, ⟨1, 3⟩⟩) .waived,
                entry 3 .warn none],
    floor,
    run := StyleRun.waiving (waivers := waivers) {
      packs := [
        { name := "one"
          rules := [Pack.styW02, needsSyntax, Pack.styW08,
            { Pack.styW02 with id := "STY-W04", title := "Doing work", refines := [.syntax] },
            { Pack.styW02 with id := "STY-X01", title := "Both",
                               refines := [.syntax, .reading] }] }]
      settings := [("STY-W08", { off := some true })]
      log := { findings := [], dispositions :=
        [{ finding := 2, status := .waived, blame := .text, reason := "A reason." }] }
      doc := Doc.of blocks
        { classes := [("stock", [.tagged "leverage" "VERB", .tagged "harness" "VERB", "two",
                                 "three"]),
                      ("intensifier", ["one"])],
          drops := [("stock", .form "robust"), ("throat", .phrase ["in", "fact"])]
          register := [("three", .technical), ("one", .plain), ("four", .rare)]
          decided := [("three", "b1"), ("four", "b2")]
          triggers := [{ kind := .ref, forms := ["one"], narrow := [.pron] },
                       { kind := .conn, forms := ["two"] }] } } }

/-! ## The lowest severity -/

#guard (content .note).shown.map (·.id) = [1, 2, 3] && (content .note).hidden = 0
#guard (content .warn).shown.map (·.id) = [1, 3] && (content .warn).hidden = 1
#guard (content .error).shown.map (·.id) = [1] && (content .error).hidden = 2
#guard ((content .note).count .error, (content .note).count .warn, (content .note).count .note) =
  (1, 1, 1)
#guard (content .note).stillOpen = 2 && (content .error).stillOpen = 1

-- A waived finding is in the list of waivers also when the report does not show it.
#guard (content .error).waivers.map (fun (entry, reason) => (entry.id, reason)) = [(2, "A reason.")]
-- A waiver in the source has the number of hits that it leaves out. The rule `STY-W08` has a
-- hit in the paragraph and is off, so its waiver leaves out no hit.
#guard (content .note).sourceWaivers.map (fun (waiver, hits) => (waiver.rule, hits)) =
  [("STY-W02", 2), ("STY-W08", 0), ("STY-S10", 0), ("STY-F01", 0), ("STY-W02", 0)]
#guard (Pack.styW08.found (content .note).run.doc).length = 1

-- The words of the document with a register, in the order of their first places, each with
-- the reader who decided it if the decision has a name. The word `four` is not in the text.
#guard (content .note).registers =
  [("one", .plain, none), ("three", .technical, some "b1")]

/-! ## The obligations -/

-- The report has the obligations of the document: the sentence raises a unit and the word
-- `two` is a connective here. The narrow form `one` raises nothing with no annotation.
#guard (content .note).raised.obligations.map (·.id) = ["O:p01:UNIT:0", "O:p01:CONN:1"]
#guard (content .note).raised.silentCounts = [(Baroco.Oblig.Kind.ref, "one", 1)]

/-! ## The Markdown text -/

#guard renderMarkdown (content .note) =
  "# Report for doc-0000@v001\n\n" ++
  "baroco 1.2.3. Source SHA-256 00. 1 paragraph, 3 words.\n\n" ++
  "Findings: 3 (1 error, 1 warn, 1 note). Open: 2.\n\n" ++
  "## p01\n\n" ++
  "- F-0001 STY-W02 error, words [0, 1) \"One\". Message 1.\n" ++
  "- F-0002 STY-W02 note, words [1, 3) \"two three\". Message 2. Status: waived.\n\n" ++
  "## Document\n\n" ++
  "- F-0003 STY-W02 warn. Message 3.\n\n" ++
  "## Checks\n\n" ++
  "- STY-W02 (Stock vocabulary): run.\n" ++
  "- STY-S10 (Agentless passives): not run. It needs the layer syntax.\n" ++
  "- STY-W08 (Intensifiers): off.\n" ++
  "- STY-W04 (Doing work): run without the layer syntax.\n" ++
  "- STY-X01 (Both): run without the layers syntax and reading.\n" ++
  "- 2 lexicon entries with a part of speech did not apply: they need the layer syntax.\n" ++
  "- No syntax annotation is in force.\n" ++
  "- Tiers T2 to T5: not in this build.\n\n" ++
  "## Obligations\n\n" ++
  "- Obligations: 2 (UNIT 1, CONN 1).\n" ++
  "- Places where a narrow form raised no obligation: 1 (REF one 1).\n\n" ++
  "## Waivers\n\n" ++
  "- F-0002: A reason.\n" ++
  "- STY-W02 in p01 (comment in the source, 2 hits left out): it is a term\n" ++
  "- STY-W08 in p01 (comment in the source, 0 hits left out): the rule is off\n" ++
  "- STY-S10 in p01 (comment in the source, 0 hits left out): the rule needs a layer\n" ++
  "- STY-F01 in p01 (comment in the source, 0 hits left out): of the title\n" ++
  "- STY-W02 in p02 (comment in the source, 0 hits left out): no such block\n\n" ++
  "## Lexicon overrides\n\n" ++
  "- The class stock does not have \"robust\": a lexicon document drops it.\n" ++
  "- The class throat does not have \"in fact\": a lexicon document drops it.\n\n" ++
  "## Registers\n\n" ++
  "- one: plain, in a lexicon file\n" ++
  "- three: technical, decided by b1\n\n" ++
  "## Lexicon audit\n\n" ++
  "- The audit of the verbs and of the nouns needs the layer syntax: no paragraph has an " ++
  "annotation in force.\n" ++
  "- The pack clarity is not certified for this document: no paragraph has a syntax " ++
  "annotation in force.\n"

-- With a higher lowest severity, the report counts what it does not show.
#guard ((renderMarkdown (content .error)).splitOn "\n").take 9 =
  ["# Report for doc-0000@v001", "",
   "baroco 1.2.3. Source SHA-256 00. 1 paragraph, 3 words.", "",
   "Findings: 1 (1 error, 0 warn, 0 note). Open: 1.", "",
   "Not shown: 2 findings below the severity error.", "",
   "## p01"]
-- A report with no shown finding about the document says so.
#guard ((renderMarkdown (content .error)).splitOn "\n").contains
  "No finding is about the document as a whole."

/-! ## A report of a version with a syntax layer -/

/-- The blocks of a source with two paragraphs. -/
def two : List Block := segment "We read payments.\n\nIt follows.".toList

/-- The rows of the first paragraph. The audit and the report read the form, the lemma and the
part of speech. -/
def rows : List Baroco.Syntax.Row :=
  [("We", "we", Baroco.Syntax.Upos.pron), ("read", "read", .verb), ("payments", "payment", .noun),
   (".", ".", .punct)].zipIdx.map fun ((form, lemma, upos), word) =>
    { word, sentence := 0, form, lemma, upos, features := []
      head := if word == 1 then none else some 1
      relation := if word == 1 then .root else .dep }

/-- A report of the two paragraphs. The first paragraph has a current annotation by each of
the readers `s1` and `s2`, and the reader `s1` has a stale annotation of the second
paragraph. A reader added a member to a class of the lexicon. -/
def layered (classes : List (String × List Baroco.Member) := [("animate", ["argue"])]) :
    Content :=
  let current (reader : String) : Option Current :=
    two.head?.map fun block => { reader, block, rows, remarks := [] }
  { doc := "doc-0000@v001", version := "1.2.3", sha := "00", blocks := two, entries := []
    floor := .note
    annotations := [("s1", ⟨1⟩, true), ("s1", ⟨2⟩, false), ("s2", ⟨1⟩, true)]
    run := {
      packs := [], settings := [], log := { findings := [], dispositions := [] }
      layer := (current "s1").toList ++ (current "s2").toList
      doc := Doc.of two
        { classes, added := [("animate", .form "argue", "b1")] }
        [(⟨1⟩, { reader := "s1", rows })] } }

-- The verbs and the nouns of the paragraphs with an annotation in force that need a decision.
#guard ((layered).verbs.map (·.word), (layered).nouns.map (·.word)) = (["read"], ["payment"])
#guard (layered).certified = []
-- With a decision for each of them, the pack is still not certified: a paragraph has no
-- annotation in force.
#guard (fun report : Content => (report.verbs, report.nouns, report.certified))
    (layered [("animate", ["argue", "read"]), ("nominal", ["payment"])]) = ([], [], [])
-- The current annotations that are not in force are those of a second reader, and the
-- stale annotations are no annotations of the words of their paragraphs.
#guard (layered).notInForce = [(⟨1⟩, "s2")] && (layered).stale = [(⟨2⟩, "s1")]

#guard ((renderMarkdown layered).splitOn "\n").drop 10 =
  ["## Checks", "",
   "- Syntax in force: s1 for p01.",
   "- Current syntax annotations that are not in force: s2 for p01.",
   "- Stale syntax annotations: s1 for p02. No check reads a stale annotation.",
   "- No syntax annotation is in force for p02.",
   "- Tiers T2 to T5: not in this build.", "",
   "## Obligations", "",
   "- Obligations: 3 (UNIT 3).",
   "- Places where a narrow form raised no obligation: 0.", "",
   "## Waivers", "", "None.", "",
   "## Lexicon overrides", "",
   "- The class animate has \"argue\": the reader b1 added it.", "",
   "## Registers", "", "None.", "",
   "## Lexicon audit", "",
   "- Verbs with no decision on the class animate: read.",
   "- Nouns that look like nominalisations, with no decision on the class nominal: payment.",
   "- The pack clarity is not certified for this document: the lists of the audit are not " ++
     "empty, and p02 has no syntax annotation in force.", ""]

/-- A report of one paragraph with an annotation in force, and with a decision for each word
that the audit asks about. -/
def certified : Content :=
  let one := two.take 1
  { layered with
    blocks := one, annotations := [("s1", ⟨1⟩, true)]
    run := { layered.run with
      layer := layered.run.layer.take 1
      doc := Doc.of one { classes := [("animate", ["read"]), ("nominal", ["payment"])] }
        [(⟨1⟩, { reader := "s1", rows })] } }

#guard certified.certified = ["clarity"]
#guard ((renderMarkdown certified).splitOn "\n").drop 32 =
  ["## Lexicon audit", "",
   "- Each verb has a decision on the class animate.",
   "- Each noun that looks like a nominalisation has a decision on the class nominal.",
   "- The pack clarity is certified for this document: each paragraph has a syntax " ++
     "annotation in force, and the lists of the audit are empty.", ""]

end BarocoTest.Report.Render
