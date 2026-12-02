import Baroco.Style.Pack.Tropes

/-!
# Tests for the detectors of patterns of words

Each detector has three cases or more where it gives a hit and three cases or
more where it does not.
-/

namespace BarocoTest.Style.Pattern

open Baroco
open Baroco.Source
open Baroco.Style

/-- The lexicon of the tests: the forms of `do` and `not`, and the classes of inflated
stakes. The word `fundamental` is in two classes of modifiers, and the word `shift` is in
two classes of nouns. -/
def lexicon : Lexicon :=
  { classes := [("do", ["do", "does", "did", "doing", "done"]), ("not", ["not", "n't"]),
                ("significance", ["crucial", "key", "fundamental"]),
                ("vague", ["aspect", "role", "shift"]),
                ("scope", ["broader", "fundamental"]), ("trend", ["trend", "shift"])] }

/-- The document of a text, with the lexicon of the tests. -/
def doc (text : String) : Doc := Doc.of (segment text.toList) lexicon

/-- The hits of a detector in a text: the paragraph, the first word and the word after the
last. -/
def spans (detect : Doc → List Hit) (text : String) : List (String × Nat × Nat) :=
  (detect (doc text)).map fun hit => (hit.para.toString, hit.span.start, hit.span.stop)

/-! ## A form of `do`, at most three words, `work` -/

-- Hits.
#guard spans doingWork "The word does a lot of work here." = [("p01", 2, 7)]
#guard spans doingWork "That premise is doing real work." = [("p01", 3, 6)]
#guard spans doingWork "It DOES WORK." = [("p01", 1, 3)]
#guard spans doingWork "The premise has done much of the work." = [("p01", 3, 8)]
#guard spans doingWork "A plain start.\n\nThe term did the work." = [("p02", 2, 5)]
-- The nearest form of `do` starts the hit.
#guard spans doingWork "It does not do any work." = [("p01", 3, 6)]
#guard (doingWork (doc "It does work.")).map (·.why) = ["a form of \"do\" before \"work\""]

-- No hit: more than three words are between.
#guard spans doingWork "It does a lot of the hard work." = []
-- No hit: after `not`, the word `work` is the verb. Either apostrophe is a negation.
#guard spans doingWork "The argument does not work." = []
#guard spans doingWork "The argument doesn't work." = []
#guard spans doingWork "The argument doesn’t work." = []
-- No hit: a punctuation mark is between.
#guard spans doingWork "We do, at work, what we can." = []
-- No hit: other words.
#guard spans doingWork "The premise works, and they make it work." = []
#guard spans doingWork "It does the workload." = []
#guard spans doingWork "" = []

/-! ## A word of one class directly before a word of another class -/

/-- The detector of inflated stakes. -/
def stakes : Doc → List Hit := adjacent [("significance", "vague"), ("scope", "trend")]

-- Hits.
#guard spans stakes "It plays a crucial role." = [("p01", 3, 5)]
#guard spans stakes "A KEY ASPECT of a broader trend." = [("p01", 1, 3), ("p01", 5, 7)]
#guard spans stakes "One.\n\nThe key role." = [("p02", 1, 3)]
#guard (stakes (doc "The broader trend.")).map (·.why) = ["class scope before class trend"]
-- Two words that match two pairs give one hit, for the first pair.
#guard (stakes (doc "A fundamental shift.")).map (·.why) =
  ["class significance before class vague"]

-- No hit: the other order, a word between, a mark between, a pair that is not listed.
#guard spans stakes "The role is crucial." = []
#guard spans stakes "A crucial new aspect." = []
#guard spans stakes "It is crucial. Role models differ." = []
#guard spans stakes "A broader aspect." = []
#guard spans stakes "Key" = [] && spans stakes "" = []

/-! ## The rules -/

#guard [Pack.styW04, Pack.styW06, Pack.styT05, Pack.styT06].map (fun rule =>
    (rule.id, rule.severity, rule.needs, rule.refines)) =
  [("STY-W04", .ban, [.words], [.syntax]), ("STY-W06", .ban, [.words], [.syntax]),
   ("STY-T05", .warn, [.words], [.reading]), ("STY-T06", .ban, [.words], [.syntax])]
-- A rule on words only refines nothing.
#guard Pack.styW02.refines = []

/-! ## The kernel evaluates the detectors -/

example : (doingWork (Doc.of (segment ['d', 'o', ' ', 'w', 'o', 'r', 'k'])
    { classes := [("do", ["do"])] })).map (·.span) = [⟨0, 2⟩] := by decide +kernel

example : (adjacent [("a", "b")] (Doc.of (segment ['k', 'e', 'y', ' ', 'r', 'o', 'l', 'e'])
    { classes := [("a", ["key"]), ("b", ["role"])] })).map (·.span) = [⟨0, 2⟩] := by
  decide +kernel

end BarocoTest.Style.Pattern
