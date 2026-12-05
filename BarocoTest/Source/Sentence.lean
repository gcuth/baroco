import Baroco.Source.Sentence

/-!
# Tests for `Baroco.Source.Sentence`
-/

namespace BarocoTest.Source.Sentence

open Baroco.Source

/-- The abbreviations of the tests. -/
def abbreviations : List String := ["dr", "etc", "cf"]

/-- Is the key with the number `code` one of the abbreviations? -/
def isAbbreviation (code : Nat) : Bool := (abbreviations.map codeOfKey).contains code

/-- The sentences of a text: for each, its first word and the word after its last word. -/
def spans (text : String) : List (Nat × Nat) :=
  (sentences isAbbreviation (words (tokenize text.toList))).map fun span =>
    (span.start, span.stop)

/-! ## A sentence ends at a full stop, a question mark or an exclamation mark -/

#guard spans "Every event has a cause. So there is something." = [(0, 6), (6, 11)]
#guard spans "Is it so? It is! Good." = [(0, 4), (4, 7), (7, 9)]
-- The worked example has four sentences.
#guard spans ("Every event has a cause. So there is something that caused every event. " ++
    "If something caused every event, it existed before anything else. " ++
    "Therefore something existed before anything else.") = [(0, 6), (6, 15), (15, 27), (27, 34)]
-- Words after the last end mark are a sentence too, and so is a text with no end mark.
#guard spans "It ends. Then more" = [(0, 3), (3, 5)]
#guard spans "A heading with no stop" = [(0, 5)]
#guard spans "" = []

/-! ## A full stop after an abbreviation or a single letter does not end a sentence -/

#guard spans "Dr. Smith agrees. He left." = [(0, 5), (5, 8)]
#guard spans "See e.g. Smith. He agrees." = [(0, 7), (7, 10)]
#guard spans "J. S. Mill wrote it." = [(0, 8)]
-- The word `I` can end a sentence.
#guard spans "So do I. He left." = [(0, 4), (4, 7)]
#guard spans "Compare cf. Kant and others, etc. and so on." = [(0, 13)]
-- A number with a decimal point is one token.
#guard spans "It costs 3.5 units. Then less." = [(0, 5), (5, 8)]
-- The cost of the rule: an abbreviation at the end of a sentence hides the end.
#guard spans "We saw cats etc. Then we left." = [(0, 9)]

/-! ## An end mark before a word in lower case does not end a sentence -/

#guard spans "Well... maybe. Yes." = [(0, 4), (4, 6)]
#guard spans "\"Why?\" he asked. Nobody knew." = [(0, 7), (7, 10)]
#guard spans "He said no! and left." = [(0, 7)]
-- An ellipsis before a capital letter ends a sentence.
#guard spans "Well... Maybe." = [(0, 2), (2, 4)]

/-! ## Closing quotation marks and brackets stay with their sentence -/

#guard spans "He asked \"Why?\" Then he left." = [(0, 6), (6, 10)]
#guard spans "(See above.) Next one." = [(0, 5), (5, 8)]
#guard spans "She said “no.” He agreed." = [(0, 6), (6, 9)]

-- A straight quotation mark after an end mark closes the sentence only if a quotation is
-- open in it. If not, the mark opens the next sentence.
#guard spans "It is so. \"Why?\" Yes, it is." = [(0, 4), (4, 8), (8, 13)]
#guard spans "He said \"no.\" \"Why?\" she asked." = [(0, 6), (6, 13)]
#guard spans "\"One.\" \"Two.\" Three." = [(0, 4), (4, 8), (8, 10)]

/-! ## A span with no words that stands for a word -/

/-- The sentences of the first block of a Markdown text. -/
def blockSpans (text : String) : List (Nat × Nat) :=
  ((segment text.toList).head?.map fun block =>
    let words := block.words
    (sentences isAbbreviation words (standIns block words)).map fun span =>
      (span.start, span.stop)).getD []

/-- The numbers of the words of the first block of a text that follow a stand-in. -/
def standInsOf (text : String) : List Nat :=
  ((segment text.toList).head?.map fun block => standIns block block.words).getD []

-- A code span, mathematics and a citation key with no brackets stand for a word. The number
-- is that of the next word.
#guard standInsOf "It is `x` here." = [2] && standInsOf "It is $x$ here." = [2]
#guard standInsOf "It is so. @smith2020 says no." = [4]
#guard standInsOf "`a` and `b`, then `c`" = [0, 1, 3]
-- A stand-in after the last word has the number after the last word.
#guard standInsOf "It is `x`" = [2]
-- A citation in brackets, a footnote reference, a comment and a link are no stand-ins.
#guard standInsOf "It is so [@smith2020]. He[^1] says <!-- no --> [this](u)." = []
#guard standInsOf "Plain text." = []

-- After an end mark, a stand-in starts a sentence, also before a word in lower case.
#guard blockSpans "It is so. @smith2020 says no." = [(0, 4), (4, 7)]
#guard blockSpans "It is so. `run` starts the tool. $x$ is the result." = [(0, 4), (4, 8), (8, 12)]
-- Without the stand-in, the word in lower case continues the sentence.
#guard blockSpans "It is so. he says no." = [(0, 8)]
-- A citation in brackets starts no sentence.
#guard blockSpans "It is so. [@smith2020] says no." = [(0, 7)]
-- A stand-in inside a sentence changes nothing, and one at the start of a paragraph too.
#guard blockSpans "The call `run` starts the tool. It ends." = [(0, 6), (6, 9)]
#guard blockSpans "`run` starts the tool. It ends." = [(0, 4), (4, 7)]
-- A stand-in after a closing quotation mark, and a stand-in before one.
#guard blockSpans "He said \"it is so.\" @jones2021 has another view." = [(0, 8), (8, 12)]
#guard blockSpans "He said \"it is so. `x`\" and left." = [(0, 7), (7, 11)]
-- A sentence can be a stand-in and an end mark. A full stop after a stand-in ends a sentence.
#guard blockSpans "See `a`. `b`. Then more." = [(0, 2), (2, 3), (3, 6)]
-- The stand-in is no abbreviation: the full stop after it ends the sentence.
#guard blockSpans "It is `dr`. Smith left." = [(0, 3), (3, 6)]
-- A stand-in after the last word starts no sentence.
#guard blockSpans "It is so. `x`" = [(0, 4)]

/-! ## End marks that follow each other end one sentence -/

#guard spans "Really?! Yes." = [(0, 3), (3, 5)]
#guard spans "No!! He left." = [(0, 3), (3, 6)]
#guard spans "Really...? Yes." = [(0, 3), (3, 5)]
-- A word in lower case after the marks continues the sentence.
#guard spans "\"What?!\" she cried. Then silence." = [(0, 8), (8, 11)]

/-! ## The sentences cover the words -/

#guard ["Every event has a cause. So there is something.", "Dr. Smith agrees. He left.",
        "\"Why?\" he asked. Nobody knew.", "A heading with no stop", "..."].all fun text =>
  let all := spans text
  let count := (words (tokenize text.toList)).length
  (all.head?.map (·.1)).getD 0 = 0 &&
  (all.getLast?.map (·.2)).getD 0 = count &&
  (all.zip (all.drop 1)).all fun (first, second) => first.2 = second.1

/-! ## The kernel evaluates the splitter -/

example : (sentences (fun _ => false) (words (tokenize "It is. So be.".toList))).map (·.stop) =
    [3, 6] := by
  decide +kernel

example : (sentences (fun _ => false) (words (tokenize "It is. so be.".toList)) [3]).map (·.stop) =
    [3, 6] := by
  decide +kernel

end BarocoTest.Source.Sentence
