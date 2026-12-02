import Baroco.Report.Render

/-!
# Tests for `Baroco.Report.Render`

The golden tests in `fixtures/golden/report` compare whole reports. These
tests look at the parts that the style rules of this build cannot yet reach:
findings below the lowest severity, findings about the document, and a rule
that did not run.
-/

namespace BarocoTest.Report.Render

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

/-- A report with an error and a note in the paragraph, and a warning about the document. -/
def content (floor : Baroco.Report.Severity) : Content :=
  { doc := "doc-0000@v001", version := "1.2.3", sha := "00", blocks,
    entries := [entry 1 .error (some ⟨⟨1⟩, ⟨0, 1⟩⟩), entry 2 .note (some ⟨⟨1⟩, ⟨1, 3⟩⟩) .waived,
                entry 3 .warn none],
    floor,
    run := {
      packs := [
        { name := "one"
          rules := [Pack.styW02, needsSyntax, Pack.styW08,
            { Pack.styW02 with id := "STY-W04", title := "Doing work", refines := [.syntax] },
            { Pack.styW02 with id := "STY-X01", title := "Both",
                               refines := [.syntax, .reading] }] },
        { name := "two", rules := [] }]
      settings := [("STY-W08", { off := some true })]
      log := { findings := [], dispositions :=
        [{ finding := 2, status := .waived, blame := .text, reason := "A reason." }] }
      doc := Doc.of blocks
        { classes := [("stock", [.tagged "leverage" "VERB", .tagged "harness" "VERB"])],
          drops := [("stock", .form "robust"), ("throat", .phrase ["in", "fact"])] } } }

/-! ## The lowest severity -/

#guard (content .note).shown.map (·.id) = [1, 2, 3] && (content .note).hidden = 0
#guard (content .warn).shown.map (·.id) = [1, 3] && (content .warn).hidden = 1
#guard (content .error).shown.map (·.id) = [1] && (content .error).hidden = 2
#guard ((content .note).count .error, (content .note).count .warn, (content .note).count .note) =
  (1, 1, 1)
#guard (content .note).stillOpen = 2 && (content .error).stillOpen = 1

-- A waived finding is in the list of waivers also when the report does not show it.
#guard (content .error).waivers.map (fun (entry, reason) => (entry.id, reason)) = [(2, "A reason.")]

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
  "- The pack two has no rule in this build.\n" ++
  "- 2 lexicon entries with a part of speech did not apply: they need the layer syntax.\n" ++
  "- Tiers T1 to T5: not in this build.\n\n" ++
  "## Waivers\n\n" ++
  "- F-0002: A reason.\n\n" ++
  "## Lexicon overrides\n\n" ++
  "- The class stock does not have \"robust\": a lexicon document drops it.\n" ++
  "- The class throat does not have \"in fact\": a lexicon document drops it.\n"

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

end BarocoTest.Report.Render
