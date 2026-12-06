import Baroco.Report.Render

/-!
# Tests for `Baroco.Report.Render`

The golden tests in `fixtures/golden/report` compare whole reports. These
tests look at the parts that the style rules cannot reach: findings below the
lowest severity, findings about the document, and a rule that did not run.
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

-- The report has the obligations of the document: the sentence raises a unit, the word `two`
-- is a connective here, and the word `three` is a technical term. The narrow form `one`
-- raises nothing with no annotation.
#guard (content .note).raised.obligations.map (·.id) =
  ["O:p01:UNIT:0", "O:p01:CONN:1", "O:p01:TERM:2"]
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
  "- Tier T2: no reading.\n" ++
  "- Intent sheet: none.\n" ++
  "- Tier T3: not run. The request has no profile.\n" ++
  "- Tier T4: not run. No well-formed reading has forms.\n" ++
  "- Tier T5: not in a report. Call certify for a certificate.\n\n" ++
  "## Obligations\n\n" ++
  "- Obligations: 3 (UNIT 1, CONN 1, TERM 1).\n" ++
  "- Places where a narrow form raised no obligation: 1 (REF one 1).\n\n" ++
  "## Readers\n\n" ++
  "None.\n\n" ++
  "## Comparisons\n\n" ++
  "None.\n\n" ++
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

-- The item of a finding that rests on the layers of readers names the readers.
#guard ((renderMarkdown { content .note with
    entries := [{ entry 1 .error (some ⟨⟨1⟩, ⟨0, 1⟩⟩) with
      finding := { check := "OBL-OPEN", severity := .error, place := some ⟨⟨1⟩, ⟨0, 1⟩⟩
                   message := "Message.", repairs := ["Do this."], readers := ["b1", "s1"] } }]
    }).splitOn "\n").contains
  "- F-0001 OBL-OPEN error, words [0, 1) \"One\". Message. Readers: b1, s1. Repair: Do this."
-- The item of a finding with flags names them.
#guard ((renderMarkdown { content .note with
    entries := [{ entry 1 .warn (some ⟨⟨1⟩, ⟨0, 1⟩⟩) with
      finding := { check := "DIFF-REF", severity := .warn, place := some ⟨⟨1⟩, ⟨0, 1⟩⟩
                   message := "Message.", repairs := ["Do this."], readers := ["b1"]
                   flags := ["not-independent", "corroborated"] } }]
    }).splitOn "\n").contains
  ("- F-0001 DIFF-REF warn, words [0, 1) \"One\". Message. Readers: b1. Flags: " ++
   "not-independent, corroborated. Repair: Do this.")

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
    two.head?.map fun block => { reader, block, sentences := [], rows, remarks := [] }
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
   "- Tier T2: no reading.",
   "- Intent sheet: none.",
   "- Tier T3: not run. The request has no profile.",
   "- Tier T4: not run. No well-formed reading has forms.",
   "- Tier T5: not in a report. Call certify for a certificate.", "",
   "## Obligations", "",
   "- Obligations: 3 (UNIT 3).",
   "- Places where a narrow form raised no obligation: 0.", "",
   "## Readers", "",
   "- s1: syntax annotations; the reader has no record.",
   "- s2: syntax annotations; the reader has no record.", "",
   "## Comparisons", "", "None.", "",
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
#guard ((renderMarkdown certified).splitOn "\n").drop 44 =
  ["## Lexicon audit", "",
   "- Each verb has a decision on the class animate.",
   "- Each noun that looks like a nominalisation has a decision on the class nominal.",
   "- The pack clarity is certified for this document: each paragraph has a syntax " ++
     "annotation in force, and the lists of the audit are empty.", ""]

/-! ## A report of a version with readings -/

/-- A unit of a paragraph that the author asserts. -/
def unit (id : String) (para start stop : Nat) : Baroco.Read.TextUnit :=
  { id, place := ⟨⟨para⟩, ⟨start, stop⟩⟩, force := .assert, holder := .author, ctx := .root }

/-- A blind reader. -/
def b1 : Baroco.Read.Reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text] }

/-- A reader on the side of the author. -/
def a1 : Baroco.Read.Reader :=
  { id := "a1", role := .author, independence := .shared, saw := [.text, .intent] }

/-- The report of the two paragraphs with the readings of two readers. The reader `b1` reads
the first paragraph, and the reader `a1` reads the second one. The first paragraph is stale
for the reading of `a1`. -/
def read : Content :=
  { layered with
    readings := [({ reader := a1, units := [unit "u1" 2 0 1] }, [⟨1⟩]),
                 ({ reader := b1, units := [unit "u1" 1 0 3] }, [])] }

-- The section of the checks names the readers of the readings, and the paragraphs that are
-- stale for a reading.
#guard (((renderMarkdown read).splitOn "\n").drop 16).take 7 =
  ["- Tier T2: the readings of a1, b1.",
   "- Stale paragraphs of readings: a1 for p01. No check reads the items of a stale paragraph.",
   "- Intent sheet: none.",
   "- Tier T3: not run. The request has no profile.",
   "- Tier T4: not run. No well-formed reading has forms.",
   "- Tier T5: not in a report. Call certify for a certificate.", ""]
-- With a profile, the section names the profile and the readings that tier T3 reads, and
-- the paragraphs that an open obligation blocks for a reader.
#guard ((renderMarkdown { read with coherence := some ("sceptic", []) }).splitOn "\n").contains
  "- Tier T3: the profile sceptic; no well-formed reading."
#guard (((renderMarkdown { read with
    coherence := some ("sceptic", [{ reader := "a1", findings := [], blocked := [], steps := [] },
                                   { reader := "b1", findings := [], blocked := [], steps := [] }])
    }).splitOn "\n").drop 19).take 2 =
  ["- Tier T3: the profile sceptic; the readings of a1, b1.",
   "- Tier T4: not run. No well-formed reading has forms."]
-- The section says what tier T4 knows of each reading with forms: the verdicts of its
-- steps, the commitments of its author, the paragraphs that an open obligation blocks, and
-- the proof files that Lean did not run.
#guard (((renderMarkdown { read with validity :=
    [{ reader := "a1", findings := [], steps := []
       commitments := { claims := [], forms := [], consistency := .inconsistent .table } },
     { reader := "b1", findings := [], steps := [], formal := true, blocked := [(⟨2⟩, 1)]
       commitments := { claims := [("P", true)], forms := [.fls]
                        consistency := .unknown (.pending false) } }]
    }).splitOn "\n").drop 20).take 5 =
  ["- Tier T4: the readings of b1.",
   "- Tier T4, the reading of b1. Verdicts: no step of the map has the mode deductive. " ++
     "Commitments of the author: 1 with a form; consistency unknown (proof not run). Proof " ++
     "files with no run: 1.",
   "- Paragraphs that tier T4 does not read: b1 for p02 (1 open obligation). An obligation " ++
     "with no answer blocks the tier for its paragraph.",
   "- Tier T4 waits for the run of a proof file. Call check with the tier T4 for the reader: " ++
     "the server then runs Lean.",
   "- Tier T5: not in a report. Call certify for a certificate."]
#guard (((renderMarkdown { read with
    coherence := some ("sceptic",
      [{ reader := "a1", findings := [], blocked := [(⟨2⟩, 1)], steps := [] },
       { reader := "b1", findings := [], blocked := [], steps := [] },
       { reader := "b2", findings := [], blocked := [(⟨1⟩, 2), (⟨3⟩, 1)], steps := [] }])
    }).splitOn "\n").drop 19).take 3 =
  ["- Tier T3: the profile sceptic; the readings of a1, b1, b2.",
   "- Paragraphs that tier T3 does not read: a1 for p02 (1 open obligation); b2 for p01 " ++
     "(2 open obligations), p03 (1 open obligation). An obligation with no answer blocks the " ++
     "tier for its paragraph.",
   "- Tier T4: not run. No well-formed reading has forms."]
-- The section of the checks says if the version has an intent sheet: the numbers of its
-- parts, and the paragraphs that are stale for it.
#guard ((renderMarkdown { read with
    sheet := some ({ thesis := some { gloss := "A thesis." }, claims := [{ gloss := "One." }] },
                   []) }).splitOn "\n").contains
  "- Intent sheet: a thesis, 1 claim, 0 referents, 0 opponents, 0 terms."
#guard ((renderMarkdown { read with sheet := some ({}, [⟨2⟩, ⟨4⟩]) }).splitOn "\n").contains
  "- Intent sheet: no thesis, 0 claims, 0 referents, 0 opponents, 0 terms; stale for p02, p04."
-- The section of the obligations has the numbers of each reading for the paragraphs that it
-- reads, and the section of the readers has the record of each reader.
#guard (((renderMarkdown read).splitOn "\n").drop 23).take 14 =
  ["## Obligations", "",
   "- Obligations: 3 (UNIT 3).",
   "- Places where a narrow form raised no obligation: 0.",
   "- Reading of a1: p02. Obligations: 1; open: 0; reasons for no answer: 0.",
   "- Reading of b1: p01. Obligations: 2; open: 0; reasons for no answer: 0.", "",
   "## Readers", "",
   "- a1: role author, independence shared; saw text, intent.",
   "- b1: role blind, independence fresh; saw text.",
   "- s1: syntax annotations; the reader has no record.",
   "- s2: syntax annotations; the reader has no record.", ""]

-- The style rules read the well-formed readings of the version. The section of the checks
-- names each paragraph with a word that no such reading reads.
#guard (((renderMarkdown { read with
    run := { read.run with readings := [{ reader := b1, units := [unit "u1" 1 0 3] }] }
    }).splitOn "\n").drop 16).take 4 =
  ["- Tier T2: the readings of a1, b1.",
   "- Stale paragraphs of readings: a1 for p01. No check reads the items of a stale paragraph.",
   "- No well-formed reading reads p02.",
   "- Intent sheet: none."]
#guard !((renderMarkdown { read with
    run := { read.run with readings := [{ reader := b1, units := [unit "u1" 1 0 3] },
                                        { reader := a1, units := [unit "u1" 2 0 1] }] }
    }).splitOn "\n").any (·.startsWith "- No well-formed reading")

/-- The report of a question in a block for which the source waives the rule `STY-S03`, in
a version where each of the readers `readers` takes the question as rhetorical. -/
def waivedQuestion (readers : List String) : Content :=
  let blocks := segment "Who could doubt this one claim of the long text?".toList
  { doc := "doc-0000@v001", version := "1.2.3", sha := "00", blocks, entries := [], floor := .note
    run := StyleRun.waiving
      (waivers := [{ rule := "STY-S03", reason := "the words of a speaker", target := ⟨1⟩ }]) {
        packs := [{ name := "one", rules := [Pack.styS03] }], settings := [], log := Log.empty
        readings := readers.map fun id =>
          { reader := { b1 with id }
            answers := [(⟨⟨1⟩, .quest, 0⟩, .given (.rhetorical "u1"))] }
        doc := Doc.of blocks { classes := [] } } }

-- A waiver leaves out the hit that a rule gives in the view of a reader: one hit, for each
-- number of readers who give it.
#guard (waivedQuestion []).sourceWaivers.map (·.2) = [0]
#guard (waivedQuestion ["b1"]).sourceWaivers.map (·.2) = [1]
#guard (waivedQuestion ["b1", "b2"]).sourceWaivers.map (·.2) = [1]
#guard (waivedQuestion ["b1", "b2"]).run.entries.isEmpty

/-- The report of the readings with two comparisons: the intent sheet with the reading of
`b1`, and the readings of `a1` and `b1`. -/
def compared : Content :=
  { read with
    comparisons :=
      [{ first := "intent", second := "b1"
         items := [{ kind := "REF", place := none, topic := "x", first := "a", second := "b",
                     differ := [] },
                   { kind := "THESIS", place := none, topic := "the thesis", first := "a",
                     second := "b", differ := ["thesis"] }] },
       { first := "a1", second := "b1", items := [] }] }

-- The section of the comparisons has the agreement of each comparison of the version, with
-- the names of its two sides.
#guard ((((renderMarkdown compared).splitOn "\n").dropWhile (· != "## Comparisons")).take 5) =
  ["## Comparisons", "",
   "- Comparison of the intent sheet and the reading of b1: REF 1 of 1, THESIS 0 of 1.",
   "- Comparison of the readings of a1 and b1: no item that a rule compares.", ""]

-- The numbers of a reading name the kinds with an open obligation, and the kinds with a
-- reason for no answer with the number of obligations of the kind.
#guard tallyText [{ kind := .unit, total := 4, na := 0, unanswered := 1 },
                  { kind := .ref, total := 3, na := 1, unanswered := 1 },
                  { kind := .back, total := 2, na := 2, unanswered := 0 }] =
  "Obligations: 9; open: 2 (UNIT 1, REF 1); reasons for no answer: 3 (REF 1 of 3, BACK 2 of 2)."
#guard tallyText [] = "Obligations: 0; open: 0; reasons for no answer: 0."
-- A reading that reads each paragraph with a word, and a reading that reads no paragraph.
#guard read.scopeText { reader := b1, units := [unit "u1" 1 0 3, unit "u2" 2 0 1] } =
  "each paragraph"
#guard read.scopeText { reader := b1 } = "no paragraph"

end BarocoTest.Report.Render
