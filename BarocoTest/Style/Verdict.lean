import Baroco.Style.Audit
import Baroco.Style.Pack

/-!
# Tests for the rules that run and fail, and for the audit of the pack `clarity`

These are the functions that a certificate states as theorems: the rules that
do not run for a version, the rules of a pack that fail, and what the audit
of the pack `clarity` finds.
-/

namespace BarocoTest.Style.Verdict

open Baroco
open Baroco.Source
open Baroco.Style

/-- A lexicon where `x` is stock vocabulary. -/
def lexicon : Lexicon := { classes := [("stock", ["x"])] }

/-- The parts of a text. -/
def parts (text : String) : List Part := layout text.toList

/-- The document of a text, with the waivers in its source. -/
def doc (text : String) : Doc := waived (Doc.of (textBlocks (parts text)) lexicon) (parts text)

/-- A reading with no unit. -/
def reading : Read.Reading :=
  { reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text] } }

/-- A row of an annotation: the word `word` with its form, its part of speech and its head. -/
def row (word : Nat) (form : String) (upos : Syntax.Upos) (head : Option Nat) : Syntax.Row :=
  { sentence := 0, word, form, lemma := form.toLower, upos, features := [], head
    relation := if head.isNone then .root else .dep }

/-- The document of the text `It works.` with an annotation of its paragraph. -/
def parsed : Doc :=
  Doc.of (textBlocks (parts "It works.")) lexicon
    [(⟨1⟩, { reader := "s1"
             rows := [row 0 "It" .pron (some 1), row 1 "works" .verb none,
                      row 2 "." .punct (some 1)] })]

/-! ## The layers of a version, and the rules that run -/

-- A version has its words and its Markdown structure. It has the syntax layer if a paragraph
-- has an annotation in force, and the layer of the readings if it has a reading.
#guard present (doc "It works.") [] == [.words, .markdown]
#guard present parsed [] == [.words, .syntax, .markdown]
#guard present (doc "It works.") [reading] == [.words, .reading, .markdown]

-- A rule that needs an absent layer does not run, and a rule that is off does not run.
#guard (missingLayer (doc "It works.") [] Pack.styW02).isNone
#guard (running [] rules (doc "It works.") []).all fun rule => !rule.needs.contains .syntax
#guard (running [] rules parsed []).any (·.needs.contains .syntax)
#guard !(running [("STY-W02", { off := some true })] rules (doc "It works.") []).any
  (·.id == "STY-W02")

-- The idle rules are the rules that do not run, in the order of the packs: the rule that is
-- off by default is one of them, and a rule that a setting turns off is one.
#guard (idle [] (doc "It works.") []).contains "STY-F05"
#guard !(idle [] (doc "It works.") []).contains "STY-W02"
#guard (idle [("STY-W02", { off := some true })] (doc "It works.") []).contains "STY-W02"
#guard (idle [] parsed [reading]).length < (idle [] (doc "It works.") []).length
#guard (idle [] (doc "It works.") []).all fun id => (rules.map (·.id)).contains id

/-! ## The rules of a pack that fail -/

/-- The settings of these tests, with the settings `more`: the rule about a paragraph of one
sentence is off, because each text of the tests is short. -/
def quiet (more : Settings := []) : Settings := ("STY-P01", { off := some true }) :: more

-- A rule with a finding fails, in its pack only, in the order of the pack.
#guard failing quiet (doc "It is x.") [] "tropes" == ["STY-W02"]
#guard failing [] (doc "It is x.") [] "tropes" == ["STY-W02", "STY-P01"]
#guard failing quiet (doc "It is good.") [] "tropes" == []
#guard failing quiet (doc "It is x.") [] "format" == []
#guard failing quiet (doc "It is x.") [] "no such pack" == []

-- A rule that is off does not fail, and a hit inside a budget is no finding.
#guard failing (quiet [("STY-W02", { off := some true })]) (doc "It is x.") [] "tropes" == []
#guard failing (quiet [("STY-W02", { budget := some (.count 1) })]) (doc "It is x.") []
  "tropes" == []
#guard failing (quiet [("STY-W02", { budget := some (.count 1) })]) (doc "It is x. So x is it.")
  [] "tropes" == ["STY-W02"]

-- The source waives a rule for a block: the rule has no finding there.
#guard failing quiet (doc "<!-- baroco: allow STY-W02 because x is a name -->\n\nIt is x.") []
  "tropes" == []
#guard failing quiet
  (doc "<!-- baroco: allow STY-W02 because x is a name -->\n\nOne.\n\nIt is x.") []
  "tropes" == ["STY-W02"]

/-! ## The audit of the pack `clarity` -/

-- With no annotation, no paragraph is parsed: the audit does not certify the pack.
#guard clarityAudit (doc "It works.") ==
  { verbs := [], nouns := [], bare := [⟨1⟩], parsed := false }
#guard (clarityAudit (doc "It works.")).reasons ==
  ["no paragraph has a syntax annotation in force"]
#guard !(clarityAudit (doc "It works.")).certifies

-- With an annotation, the verb of the paragraph needs a decision on the class `animate`.
#guard (clarityAudit parsed).verbs.map (·.word) == ["works"]
#guard (clarityAudit parsed).bare == [] && (clarityAudit parsed).parsed
#guard (clarityAudit parsed).reasons == ["the lists of the audit are not empty"]

/-- The parsed document with a decision for its verb. -/
def decided : Doc :=
  { parsed with lexicon := { classes := [("animate", ["works"])] } }

-- With a decision for each word and an annotation of each paragraph, the pack is certified.
#guard clarityAudit decided == { verbs := [], nouns := [], bare := [], parsed := true }
#guard (clarityAudit decided).certifies

-- A paragraph with a word and no annotation stops the certification.
#guard ({ clarityAudit decided with bare := [⟨2⟩] } : ClarityAudit).reasons ==
  ["p02 has no syntax annotation in force"]
#guard ({ clarityAudit decided with bare := [⟨2⟩, ⟨3⟩] } : ClarityAudit).reasons ==
  ["p02, p03 have no syntax annotation in force"]

end BarocoTest.Style.Verdict
