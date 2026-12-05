import Baroco.Style.Pack.Tropes

/-!
# Tests for the detectors that read sentences

Each detector has three cases or more where it gives a hit and three cases or
more where it does not.
-/

namespace BarocoTest.Style.Sentences

open Baroco
open Baroco.Source
open Baroco.Style

/-- The lexicon of the tests: the words that open a denial, and some ordinals. -/
def lexicon : Lexicon :=
  { classes := [("denial", ["no", "not"]), ("ordinal", ["first", "second", "third", "finally"])] }

/-- The document of a text, with the lexicon of the tests. -/
def doc (text : String) : Doc := Doc.of (segment text.toList) lexicon

/-- The hits of a detector in a text: the paragraph, the first word and the word after the
last. -/
def spans (detect : Doc → List Hit) (text : String) : List (String × Nat × Nat) :=
  (detect (doc text)).map fun hit => (hit.para.toString, hit.span.start, hit.span.stop)

/-- The reasons of the hits of a detector in a text. -/
def reasons (detect : Doc → List Hit) (text : String) : List String :=
  (detect (doc text)).map (·.why)

/-! ## The sentences of a paragraph, with their words -/

/-- The sentences of the first paragraph of a text. -/
def sentencesOf (text : String) : List Sentence :=
  ((doc text).paras.head?.map (·.sentenceWords)).getD []

#guard (sentencesOf "It is so. \"Why?\" Yes, it is.").map (fun sentence =>
    (sentence.span, sentence.words.map (·.form), sentence.length,
     sentence.opening.map (·.key), sentence.isQuestion)) =
  [(⟨0, 4⟩, ["It", "is", "so", "."], 3, some "it", false),
   (⟨4, 8⟩, ["\"", "Why", "?", "\""], 1, some "why", true),
   (⟨8, 13⟩, ["Yes", ",", "it", "is", "."], 3, some "yes", false)]
-- The first two words are compared by their keys; a sentence of one word has none.
#guard (sentencesOf "We NEED time. No.").map (fun sentence =>
    sentence.firstTwo.map fun (first, second) => (first.key, second.key)) =
  [some ("we", "need"), none]
#guard (sentencesOf "We NEED time. We need Time.").map (·.firstTwoCodes) =
  [some (codeOfKey "we", codeOfKey "need"), some (codeOfKey "we", codeOfKey "need")]
-- Each mark of a run of end marks can make a question.
#guard (sentencesOf "Really?! Yes. No!").map (·.isQuestion) = [true, false, false]
-- A sentence of 8 words is short, and a sentence of 9 words or of no word is not.
#guard (sentencesOf ("One two three four five six seven eight. " ++
    "One two three four five six seven eight nine.")).map (·.isShort) = [true, false]
#guard (sentencesOf "—").map (fun sentence => (sentence.length, sentence.isShort)) = [(0, false)]

/-! ## STY-S02: sentences that open with a denial, then a short sentence -/

-- Hits.
#guard spans countdown "Not a bug. Not a feature. A design flaw." = [("p01", 0, 12)]
#guard spans countdown "It failed. No rules. No limits. No fear. Only freedom. So what." =
  [("p01", 3, 15)]
#guard spans countdown "One.\n\nNOT this. Not that. It is the other one." = [("p02", 0, 12)]
#guard reasons countdown "Not a bug. Not a feature. A design flaw." =
  ["2 sentences that open with a denial, then a short sentence"]
#guard reasons countdown "No rules. No limits. No fear. Only freedom." =
  ["3 sentences that open with a denial, then a short sentence"]

-- No hit: one denial; a long sentence after the denials; no sentence after them.
#guard spans countdown "Not a bug. A design flaw." = []
#guard spans countdown ("Not a bug. Not a feature. It is the result of a choice that the " ++
    "team made.") = []
#guard spans countdown "It is a flaw. Not a bug. Not a feature." = []
-- No hit: the denials do not follow each other, or the words only start like a denial.
#guard spans countdown "Not a bug. It works. Not a feature. A flaw." = []
#guard spans countdown "Nothing is lost. Notably, it works. Fine." = []
-- No hit: the short sentence is in the next paragraph.
#guard spans countdown "Not a bug. Not a feature.\n\nA design flaw." = []

/-! ## STY-S03: a question, then a short sentence -/

-- Hits.
#guard spans answered "Why does this matter? Because it does." = [("p01", 0, 9)]
#guard spans answered "It is odd. Is this a problem? No. We go on." = [("p01", 4, 11)]
#guard spans answered "He asked, \"Is it true?\" It is." = [("p01", 0, 12)]
-- After two questions, the second question has the answer.
#guard spans answered "Is it true? Is it false? No." = [("p01", 4, 10)]
#guard reasons answered "Is it so? Yes." = ["a question, then a sentence of at most 8 words"]

-- No hit: a long answer; no sentence after the question; no question.
#guard spans answered ("Why does this matter? It matters because the second premise needs " ++
    "it in each case.") = []
#guard spans answered "It is so. Why does this matter?" = []
#guard spans answered "It matters. It does." = []
-- No hit: the answer is in the next paragraph.
#guard spans answered "Why does this matter?\n\nBecause it does." = []

/-! ## STY-S04: three sentences or more with the same first two words -/

-- Hits.
#guard spans repeatedOpenings "We need time. We need money. We need luck." = [("p01", 0, 12)]
#guard spans repeatedOpenings "So. It is red. IT IS blue. It is green. It is gold. Then more." =
  [("p01", 2, 18)]
#guard spans repeatedOpenings ("One.\n\nWe need air. We need bread. We need coal. " ++
    "It is dry. It is early. It is fine.") = [("p02", 0, 12), ("p02", 12, 24)]
#guard reasons repeatedOpenings "So. It is red. IT IS blue. It is green. It is gold. Then more." =
  ["4 sentences open with \"it is\""]

-- No hit: two sentences; another second word; a sentence between; sentences of one word.
#guard spans repeatedOpenings "We need time. We need money. They left." = []
#guard spans repeatedOpenings "We need time. We want money. We need luck." = []
#guard spans repeatedOpenings "We need time. It is late. We need money. We need luck." = []
#guard spans repeatedOpenings "No. No. No. No." = []
-- No hit: the sentences are in three paragraphs.
#guard spans repeatedOpenings "We need time.\n\nWe need money.\n\nWe need luck." = []

/-! ## STY-S05: two semicolons or more in a sentence -/

-- Hits.
#guard spans semicolonChains "We came; we saw; we left." = [("p01", 0, 9)]
#guard spans semicolonChains "It works. One; two; three; four." = [("p01", 3, 11)]
#guard spans semicolonChains "A.\n\nOne; two; three." = [("p02", 0, 6)]
#guard reasons semicolonChains "It works. One; two; three; four." = ["3 semicolons in one sentence"]

-- No hit: one semicolon; semicolons in two sentences; commas.
#guard spans semicolonChains "We came; we left." = []
#guard spans semicolonChains "One; two. Three; four." = []
#guard spans semicolonChains "We came, we saw, we left." = []

/-! ## STY-P03: three sentences or paragraphs in a row that open with ordinals -/

-- Hits: sentences of one paragraph.
#guard spans ordinalRuns "First, we plan. Second, we build. Third, we test." = [("p01", 0, 15)]
#guard spans ordinalRuns ("We act. FIRST we plan. Second we build. Finally we test. " ++
    "Then we rest.") = [("p01", 3, 15)]
#guard reasons ordinalRuns "First, we plan. Second, we build. Third, we test." =
  ["3 sentences open with an ordinal"]
-- Hits: paragraphs. The hit is the ordinal of the first paragraph.
#guard spans ordinalRuns ("Intro.\n\nFirst, we plan.\n\nSecond, we build it. It is hard.\n\n" ++
    "Finally, we test.") = [("p02", 0, 1)]
#guard reasons ordinalRuns "First, plan.\n\nSecond, build.\n\nThird, test.\n\nFinally, rest." =
  ["4 paragraphs open with an ordinal"]

-- No hit: two sentences; a sentence between; two paragraphs; a paragraph between.
#guard spans ordinalRuns "First, we plan. Second, we build. Then we test." = []
#guard spans ordinalRuns "First, we plan. Then we build. Second, we test. Third, we rest." = []
#guard spans ordinalRuns "First, we plan.\n\nSecond, we build." = []
#guard spans ordinalRuns "First, we plan.\n\nThen we build.\n\nSecond, we test.\n\nThird, we rest." = []
-- No hit: three list items are a list, not a list that is written as prose.
#guard spans ordinalRuns "- First, we plan.\n- Second, we build.\n- Third, we test." = []
-- No hit: the ordinal is not the first word.
#guard spans ordinalRuns "The first is red. The second is blue. The third is green." = []

/-! ## STY-P01: short sentences, and a short paragraph of one sentence -/

-- Hits: a sentence of at most 4 words, in a paragraph of more than one sentence.
#guard spans shortSentences "It rained for the whole day. We stayed. The old roof leaked again." =
  [("p01", 7, 10)]
#guard spans shortSentences "We all stayed inside. It rained for the whole day. Why?" =
  [("p01", 0, 5), ("p01", 12, 14)]
#guard reasons shortSentences "We all stayed inside. It rained for the whole day. Why?" =
  ["a sentence of 4 words", "a sentence of 1 word"]
-- Hits: a paragraph of one sentence with at most 8 words. Its reaction is a ban.
#guard spans shortSentences "It rained for the whole day, and we stayed.\n\nThen it stopped." =
  [("p02", 0, 4)]
#guard spans shortSentences "One two three four five six seven eight." = [("p01", 0, 9)]
#guard ((shortSentences (doc "No.\n\nWe all stayed. It rained.")).map fun hit =>
    (hit.para.toString, hit.why, hit.severity)) =
  [("p01", "a paragraph of one sentence with 1 word", some .ban),
   ("p02", "a sentence of 3 words", none), ("p02", "a sentence of 2 words", none)]

-- No hit: a sentence of 5 words; a paragraph of one sentence with 9 words.
#guard spans shortSentences "We all stayed inside today. It rained for the whole day." = []
#guard spans shortSentences "One two three four five six seven eight nine." = []
-- No hit: words with no end mark are not a sentence here, as in a title.
#guard spans shortSentences "A Title Of Four" = []
#guard spans shortSentences "It rained for the whole day. We stayed" = []
#guard spans shortSentences "" = []

-- No hit of the second kind: a heading, a list item, a block quotation and a footnote
-- definition are not paragraphs.
#guard spans shortSentences "# No.\n\n- It rained.\n\n> We stayed.\n\n[^1]: It stopped." = []
-- A short sentence in one of them is a hit of the first kind.
#guard spans shortSentences "- It rained for the whole day. We stayed. So what?" =
  [("p01", 7, 10), ("p01", 10, 13)]

/-- The findings of `STY-P01` in a text: the severity, the first word and the message. -/
def shortFindings (text : String) : List (Report.Severity × String × Nat × String) :=
  (Pack.styP01.findings (doc text)).map fun finding =>
    (finding.severity, (finding.place.map (·.para.toString)).getD "",
     (finding.place.map (·.span.start)).getD 0, finding.message)

-- The budget permits one short sentence in a text of at most 300 words. The short paragraph
-- is a ban, and the budget does not count it.
#guard shortFindings "It rained for the whole day. We stayed. The roof leaked. So what?\n\nNo." =
  [(.warn, "p01", 10, "Short sentence for effect (a sentence of 3 words). " ++
      "This is hit 2 of 3; the budget is 1 for each 300 words."),
   (.warn, "p01", 14, "Short sentence for effect (a sentence of 2 words). " ++
      "This is hit 3 of 3; the budget is 1 for each 300 words."),
   (.error, "p02", 0, "Short sentence for effect (a paragraph of one sentence with 1 word).")]

/-! ## STY-C07: sentences of nearly one length -/

-- The coefficient of variation is the standard deviation divided by the mean. Lengths of 14
-- and 26 have the mean 20 and the deviation 6: the coefficient is 0.30.
#guard isFlat (List.replicate 6 14 ++ List.replicate 6 26)
#guard isFlat (List.replicate 12 10)
#guard isFlat [7, 7, 7, 7, 8, 7, 8, 9, 8, 8, 8, 9]
-- Lengths of 13 and 27 have the deviation 7: the coefficient is 0.35, which is not under 0.35.
#guard !isFlat (List.replicate 6 13 ++ List.replicate 6 27)
#guard !isFlat (List.replicate 6 5 ++ List.replicate 6 15)
#guard !isFlat [3, 30, 3, 30, 12, 12, 12, 12, 12, 12, 12, 12]

/-- A paragraph of `count` sentences that are each `sentence`. -/
def repeated (count : Nat) (sentence : String) : String :=
  " ".intercalate (List.replicate count sentence)

/-- A text of `count` sentences of 5 words, in paragraphs of 4 sentences. -/
def even (count : Nat) : String :=
  "\n\n".intercalate <| List.replicate (count / 4) (repeated 4 "One two three four five.") ++
    (if count % 4 == 0 then [] else [repeated (count % 4) "One two three four five."])

/-- A text of 8 sentences of 5 words and 4 sentences of 20 words. -/
def uneven : String :=
  even 8 ++ "\n\n" ++ repeated 4 ("One two three four five six seven eight nine ten eleven " ++
    "twelve thirteen fourteen fifteen sixteen seventeen eighteen nineteen twenty.")

#guard flatRhythm (doc (even 12)) =
  ["the lengths of the sentences vary by less than 35% of their mean"]
#guard (flatRhythm (doc (even 30))).length = 1
-- No reason: fewer than 12 sentences; lengths that vary.
#guard flatRhythm (doc (even 11)) = []
#guard flatRhythm (doc uneven) = []
#guard flatRhythm (doc "") = []
-- One short sentence among eleven sentences of one length does not change the rhythm.
#guard (flatRhythm (doc (even 11 ++ " So."))).length = 1

-- The finding is about the document as a whole: it has no place.
#guard (Pack.styC07.findings (doc (even 12))) =
  [{ check := "STY-C07", severity := .note, place := none,
     message := "Flat rhythm (the lengths of the sentences vary by less than 35% of their mean).",
     evidence := [("rule", .text "Flat rhythm"),
                  ("why", .text "the lengths of the sentences vary by less than 35% of their mean")],
     repairs := ["Vary the length of the sentences."] }]
-- In the findings of a document, a finding about the document is after the findings in words.
#guard ((findings [Pack.styC07, Pack.styS04] (doc (even 12))).map fun finding =>
    (finding.check, finding.place.map (·.para.toString))) =
  [("STY-S04", some "p01"), ("STY-S04", some "p02"), ("STY-S04", some "p03"), ("STY-C07", none)]

/-! ## The rules -/

#guard [Pack.styS02, Pack.styS03, Pack.styS04, Pack.styS05, Pack.styP01, Pack.styP03].map
    (fun rule => (rule.id, rule.severity, rule.needs, rule.refines)) =
  [("STY-S02", .ban, [.words], [.syntax]), ("STY-S03", .ban, [.words], [.syntax, .reading]),
   ("STY-S04", .ban, [.words], [.syntax]), ("STY-S05", .warn, [.words], [.syntax]),
   ("STY-P01", .warn, [.words], [.syntax]), ("STY-P03", .warn, [.words], [.syntax])]
#guard Pack.styP01.budget = some (.rate 1 300)
#guard (Pack.styC07.id, Pack.styC07.severity, Pack.styC07.needs, Pack.styC07.refines) =
  ("STY-C07", .note, [.words], [.syntax])

/-! ## The kernel evaluates the detectors -/

/-- A short text with a hit of each detector that reads sentences. -/
def sample : Doc :=
  Doc.of (segment ("No cat. No dog. Why; so; then? Yes. First go. First stay. " ++
      "First rest.").toList)
    { classes := [("denial", ["no"]), ("ordinal", ["first"])] }

example : (countdown sample).map (·.span) = [⟨0, 12⟩] := by decide +kernel
example : (answered sample).map (·.span) = [⟨6, 14⟩] := by decide +kernel
example : (repeatedOpenings sample).length = 0 := by decide +kernel
example : (semicolonChains sample).map (·.span) = [⟨6, 12⟩] := by decide +kernel
example : (ordinalRuns sample).map (·.span) = [⟨14, 23⟩] := by decide +kernel
example : isFlat [5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 5, 6] = true := by decide +kernel
example : flatRhythm sample = [] := by decide +kernel
example : (shortSentences sample).map (·.span) =
    [⟨0, 3⟩, ⟨3, 6⟩, ⟨6, 12⟩, ⟨12, 14⟩, ⟨14, 17⟩, ⟨17, 20⟩, ⟨20, 23⟩] := by decide +kernel

end BarocoTest.Style.Sentences
