import Baroco.Style.Pack

/-!
# Tests for the rule model, the lexical detector and the first rules

Each rule has three cases or more where it gives a hit and three cases or more
where it does not.
-/

namespace BarocoTest.Style.Lexical

open Baroco
open Baroco.Source
open Baroco.Report
open Baroco.Style

/-- A lexicon for the tests. -/
def lexicon : Lexicon :=
  { classes := [("stock", ["delve", "delves", "robust", "utilized"]), ("hype", ["vibrant"])] }

/-- The document of a text, with the lexicon of the tests. -/
def doc (text : String) : Doc := Doc.of (segment text.toList) lexicon

/-- The hits of a rule in a text: the paragraph, the first word and the word after the last. -/
def hits (rule : Rule) (text : String) : List (String × Nat × Nat) :=
  (rule.hits (doc text)).map fun hit => (hit.para.toString, hit.span.start, hit.span.stop)

/-! ## The document: paragraphs with words and sentences -/

/-- The sentences of each paragraph of a text, with the abbreviation `dr`. -/
def sentenceSpans (text : String) : List (List (Nat × Nat)) :=
  (Doc.of (segment text.toList) { classes := [("abbreviation", ["dr"])] }).paras.map fun para =>
    para.sentences.map fun span => (span.start, span.stop)

#guard sentenceSpans "Dr. Smith agrees. He left.\n\nOne more." = [[(0, 5), (5, 8)], [(0, 3)]]
-- With no abbreviation class, the full stop after `Dr` ends a sentence.
#guard ((doc "Dr. Smith agrees.").paras.map fun para => para.sentences.length) = [2]

/-! ## The lexical detector: each word whose form is in a class -/

#guard (lexical "stock" (doc "We delve into robust claims.")).map (fun hit =>
    (hit.span.start, hit.span.stop, hit.why)) =
  [(1, 2, "class stock"), (3, 4, "class stock")]
#guard (lexical "hype" (doc "We delve into robust claims.")) = []
#guard (lexical "nothing" (doc "We delve into robust claims.")) = []

/-! ## Multiword members -/

/-- A document with multiword members in the class `throat`. -/
def throat (text : String) : Doc :=
  Doc.of (segment text.toList)
    { classes := [("throat", [.phrase ["it", "is", "worth", "noting"], .phrase ["importantly", ","],
                               .form "notably", .phrase ["worth", "noting"]])] }

/-- The spans of the hits of the class `throat` in a text. -/
def throatSpans (text : String) : List (Nat × Nat) :=
  (lexical "throat" (throat text)).map fun hit => (hit.span.start, hit.span.stop)

#guard throatSpans "It is worth noting that this holds." = [(0, 4), (2, 4)]
#guard throatSpans "Importantly, it holds. Notably so." = [(0, 2), (5, 6)]
-- A multiword member matches forms that follow each other, and no part of it alone.
#guard throatSpans "It is worth a note." = []
#guard throatSpans "Importantly it holds." = []
#guard throatSpans "It is" = []
-- A multiword member does not cross a paragraph.
#guard throatSpans "It is worth\n\nnoting." = []

#guard startsWith (["it", "is"].map codeOfKey) ((throat "It IS so").paras.flatMap (·.words))
#guard !startsWith (["it", "is"].map codeOfKey) ((throat "It").paras.flatMap (·.words))
#guard startsWith [] []

/-! ## Members by the lemma, with a syntax annotation -/

/-- The lexicon of the tests of lemmas: two forms, and a lemma with a part of speech. -/
def tagged : Lexicon :=
  { classes := [("stock", [.form "delve", .form "paradigm", .tagged "leverage" "VERB"])]
    register := [("paradigm", .technical)] }

/-- The document of a text of one paragraph, where the reader `s1` gave each word the lemma
and the part of speech of `rows`. With no rows, the paragraph has no parse. -/
def parsed (text : String) (rows : List (String × Syntax.Upos)) : Doc :=
  let blocks := segment text.toList
  Doc.of blocks tagged <| if rows.isEmpty then [] else
    (blocks.take 1).map fun block =>
      (block.id, { reader := "s1", rows := (block.words.zip rows).map fun (word, lemma, upos) =>
        { word := word.index, sentence := 0, form := word.form, lemma, upos, features := [],
          head := none, relation := .root } })

/-- The text of the tests of lemmas, and the rows of its words. -/
def delved : String := "We delved into the leverage and leveraged it, and delve on."
@[inherit_doc delved] def delvedRows : List (String × Syntax.Upos) :=
  [("we", .pron), ("Delve", .verb), ("into", .adp), ("the", .det), ("leverage", .noun),
   ("and", .cconj), ("leverage", .verb), ("it", .pron), (",", .punct), ("and", .cconj),
   ("delve", .verb), ("on", .adp), (".", .punct)]

/-- The first word and the reason of each hit of the class `stock`. -/
def stockHits (document : Doc) : List (Nat × String) :=
  (lexical "stock" document).map fun hit => (hit.span.start, hit.why)

-- With no parse, a member matches by the form only, and a member with a part of speech
-- matches nothing.
#guard stockHits (parsed delved []) = [(10, "class stock")]
-- With a parse, a member matches by the lemma too, and a member with a part of speech
-- matches a word with this lemma and this part of speech. The lemma is compared by its key.
#guard stockHits (parsed delved delvedRows) =
  [(1, "class stock"), (6, "class stock"), (10, "class stock")]

-- The rule does not give a hit by the lemma without the parse, so its finding names the
-- reader. A hit by the form names no reader.
#guard ((Pack.styW02.findings (parsed delved delvedRows)).map fun finding =>
    (finding.place.map (·.span.start), finding.readers)) =
  [(some 1, ["s1"]), (some 6, ["s1"]), (some 10, [])]

-- A word whose lemma has the register `technical` is exempt where the rule exempts terms.
#guard ((lexicalNonTechnical "stock" (parsed "The paradigms delved." [("the", .det),
    ("paradigm", .noun), ("delve", .verb), (".", .punct)])).map (·.span.start)) = [2]
#guard ((lexical "stock" (parsed "The paradigms delved." [("the", .det),
    ("paradigm", .noun), ("delve", .verb), (".", .punct)])).map (·.span.start)) = [1, 2]

-- The members of a class with a part of speech.
#guard tagged.tagged "stock" = [("leverage", "VERB")] && tagged.tagged "hype" = []

/-! ## The inside of a quotation -/

/-- The quoted words of each paragraph of a text: for each quotation, its first word and the
word after its last word. -/
def quotedOf (text : String) : List (List (Nat × Nat)) :=
  (doc text).paras.map fun para => para.quoted.map fun span => (span.start, span.stop)

-- The words between two quotation marks are quoted: the marks are not.
#guard quotedOf "He said \"we delve\" twice." = [[(3, 5)]]
#guard quotedOf "A “robust” and “vibrant” claim." = [[(2, 3), (6, 7)]]
-- Each word of a block quotation is quoted.
#guard quotedOf "> We delve.\n> It is robust.\n\nWe delve." = [[(0, 7)], []]
-- A quotation mark with no partner quotes nothing, and a single quotation mark is no mark
-- of a quotation: it can be an apostrophe.
#guard quotedOf "He said \"we delve twice." = [[]]
#guard quotedOf "The students' books and the 'robust' claim." = [[]]
#guard quotedOf "No quotation here." = [[]]

-- A rule does not read the inside of a quotation.
#guard hits Pack.styW02 "He said \"we delve\" and we delve." = [("p01", 8, 9)]
#guard hits Pack.styW02 "> We delve.\n\nIt is “robust”, they say." = []
-- A hit with a word outside the quotation is a hit.
#guard ((Pack.styW02.hits (Doc.of (segment "It \"is robust\" here.".toList)
    { classes := [("stock", [.phrase ["robust", "\"", "here"]])] })).map fun hit =>
    (hit.span.start, hit.span.stop)) = [(3, 6)]
-- The detector finds the words; the rule leaves them out. A rule can read quotations.
#guard (Pack.styW02.detect (doc "He said \"we delve\".")).length = 1
#guard ((({ Pack.styW02 with inQuotations := true } : Rule).hits (doc "He said \"we delve\".")).map
    fun hit => hit.span.start) = [4]
-- The rules of the pack `format` read quotations: the characters are those of the document.
#guard Pack.format.rules.all (·.inQuotations) && !Pack.tropes.rules.any (·.inQuotations)
#guard !Pack.estimative.rules.any (·.inQuotations)

/-! ## A form matches by its key -/

/-- The spans of the hits of the class `suspense` in a text, where `here's the thing` and
`cutting-edge` are members. -/
def keyedHits (text : String) : List (Nat × Nat) :=
  let lexicon : Lexicon :=
    { classes := [("suspense", [.phrase ["here", "'s", "the", "thing"], .form "cutting-edge"])] }
  (lexical "suspense" (Doc.of (segment text.toList) lexicon)).map fun hit =>
    (hit.span.start, hit.span.stop)

#guard keyedHits "Here's the thing." = [(0, 4)]
-- The right single quotation mark is an apostrophe, and the non-breaking hyphen is a hyphen.
#guard keyedHits "HERE’S THE THING." = [(0, 4)]
#guard keyedHits ("A cutting" ++ String.singleton (Char.ofNat 0x2011) ++ "edge idea.") = [(1, 2)]
#guard keyedHits "Here is the thing." = []

/-! ## STY-F03: the characters of a class -/

/-- The spans of the hits of the characters of the class `decor` in a text. -/
def decorHits (text : String) : List (Nat × Nat) :=
  let lexicon : Lexicon := { classes := [("decor", ["→", "“", "”", "’", "•"])] }
  (characters "decor" (Doc.of (segment text.toList) lexicon)).map fun hit =>
    (hit.span.start, hit.span.stop)

-- Hits: a word that is a character of the class.
#guard decorHits "The premise → the conclusion." = [(2, 3)]
#guard decorHits "She said “no” twice." = [(2, 3), (4, 5)]
#guard decorHits "• One point.\n\n• Two." = [(0, 1), (0, 1)]
-- Hits: a word that has a character of the class.
#guard decorHits "It doesn’t follow." = [(2, 3)]
#guard decorHits "O’Brien left." = [(0, 1)]
#guard (characters "decor" (Doc.of (segment "A → B".toList)
    { classes := [("decor", ["→"])] })).map (·.why) = ["class decor"]

-- No hit: the plain characters.
#guard decorHits "She said \"no\" twice." = []
#guard decorHits "It doesn't follow." = []
#guard decorHits "The premise -> the conclusion — at last." = []
#guard decorHits "" = []

/-! ## The exemption of a technical use -/

/-- A document where `framework` is a grand noun, with the register `register` if there is one. -/
def grand (text : String) (register : Option Register) : Doc :=
  Doc.of (segment text.toList)
    { classes := [("grand-noun", ["framework", "paradigm"])],
      register := (register.map fun value => ("framework", value)).toList }

#guard (Pack.styW03.detect (grand "A framework and a paradigm." none)).map (·.span.start) = [1, 4]
-- A word with the register `technical` gives no hit; another register does not exempt.
#guard (Pack.styW03.detect (grand "A Framework and a paradigm." (some .technical))).map
    (·.span.start) = [4]
#guard (Pack.styW03.detect (grand "A framework and a paradigm." (some .rare))).map
    (·.span.start) = [1, 4]
-- A rule with no exemption does not read the register.
#guard (lexical "grand-noun" (grand "A framework." (some .technical))).length = 1
#guard (lexicalNonTechnical "grand-noun" (grand "A framework." (some .technical))).length = 0

/-! ## Findings at one word are in a fixed order -/

/-- The checks and spans of the findings of two classes that overlap. -/
def overlapping : List (String × Nat × Nat) :=
  let lexicon : Lexicon :=
    { classes := [("stock", [.form "it", .phrase ["it", "is"]]), ("sincerity", [.form "it"])] }
  (findings [Pack.styW07, Pack.styW02] (Doc.of (segment "It is so.".toList) lexicon)).filterMap
    fun finding => finding.place.map fun place => (finding.check, place.span.start, place.span.stop)

-- By the first word, then by the word after the last word, then by the check id.
#guard overlapping = [("STY-W02", 0, 1), ("STY-W07", 0, 1), ("STY-W02", 0, 2)]

/-! ## STY-W02: stock vocabulary -/

-- Hits.
#guard hits Pack.styW02 "We delve into the question." = [("p01", 1, 2)]
#guard hits Pack.styW02 "Robust results follow." = [("p01", 0, 1)]
#guard hits Pack.styW02 "They UTILIZED the method." = [("p01", 1, 2)]
#guard hits Pack.styW02 "It delves, and the result is robust." = [("p01", 1, 2), ("p01", 7, 8)]
#guard hits Pack.styW02 "A plain start.\n\nThen we delve." = [("p02", 2, 3)]

-- No hits.
#guard hits Pack.styW02 "We examine the question." = []
#guard hits Pack.styW02 "The delver dug a hole." = []
#guard hits Pack.styW02 "A robust-looking bridge." = []
#guard hits Pack.styW02 "Roburst is a wine." = []
#guard hits Pack.styW02 "" = []

/-! ## A rule on two classes, and a rule that warns -/

/-- A document with one member in each of the classes `hype` and `filler`. -/
def puffed (text : String) : Doc :=
  Doc.of (segment text.toList)
    { classes := [("hype", ["amazing"]), ("filler", [.phrase ["a", "sense", "of"]])] }

-- The detector reads one class after the other.
#guard ((Pack.styT09.detect (puffed "A sense of an amazing day.")).map fun hit =>
    (hit.span.start, hit.span.stop, hit.why)) = [(4, 5, "class hype"), (0, 3, "class filler")]
-- The hits of the rule are in text order, whatever the order of the classes.
#guard ((Pack.styT09.hits (puffed "A sense of an amazing day.")).map fun hit =>
    (hit.span.start, hit.span.stop, hit.why)) = [(0, 3, "class filler"), (4, 5, "class hype")]
#guard ((findings [Pack.styT09] (puffed "A sense of an amazing day.")).filterMap fun finding =>
    finding.place.map (·.span.start)) = [0, 4]
-- So a budget permits the first hits of the text, not the hits of the first class.
#guard (({ Pack.styT09 with budget := some (.count 1) } : Rule).findings
    (puffed "A sense of an amazing day.")).map (·.message) =
  ["Hype or filler (class hype). This is hit 2 of 2; the budget is 1 for each document."]

/-- Stock vocabulary with a detector that gives its hits last hit first. -/
def lastFirst : Rule := { Pack.styW02 with detect := fun doc => (Pack.styW02.detect doc).reverse }

-- Text order: by paragraph, then by the first word, then by the word after the last word.
#guard ((lastFirst.hits (doc "We delve.\n\nA robust result delves.")).map fun hit =>
    (hit.para.toString, hit.span.start)) = [("p01", 1), ("p02", 1), ("p02", 3)]
#guard (((lastFirst.hits (Doc.of (segment "It is so.".toList)
      { classes := [("stock", [.phrase ["it", "is"], .form "it"])] })).map fun hit =>
    (hit.span.start, hit.span.stop))) = [(0, 1), (0, 2)]
#guard (Pack.styT03.severity, Pack.styT10.severity, Pack.styT09.severity) = (.warn, .warn, .ban)

/-! ## Findings of a rule -/

/-- The findings of stock vocabulary in a text. -/
def found (text : String) : List Finding := findings [Pack.styW02] (doc text)

#guard found "We delve into the question." =
  [{ check := "STY-W02", severity := .error, place := some ⟨⟨1⟩, ⟨1, 2⟩⟩,
     message := "Stock vocabulary (class stock).",
     evidence := [("rule", .text "Stock vocabulary"), ("why", .text "class stock")],
     repairs := ["Use a plain word, or remove the word."] }]

-- Findings are in text order.
#guard (found "It is robust.\n\nWe delve. It delves.").map (fun finding =>
    finding.place.map fun place => (place.para.toString, place.span.start)) =
  [some ("p01", 2), some ("p02", 1), some ("p02", 4)]
#guard found "We examine the question." = []

-- A banned pattern is an error; the other severities keep their names.
#guard [Style.Severity.ban, .warn, .note].map (·.toReport) = [.error, .warn, .note]

/-! ## The kernel evaluates a rule

The proof uses `decide +kernel`: the kernel evaluates functions on strings, and the
elaborator does not.
-/

example : (Pack.styW02.detect (Doc.of (segment ['w', 'e', ' ', 'D', 'e', 'l', 'v', 'e'])
    { classes := [("stock", ["delve"])] })).map (·.span.start) = [1] := by decide +kernel

example : (findings [Pack.styW02] (Doc.of (segment ['n', 'o', ' ', 'h', 'i', 't'])
    { classes := [("stock", ["delve"])] })) = [] := by decide +kernel

example : (Pack.styF03.detect (Doc.of (segment ['a', ' ', '→', ' ', 'b'])
    { classes := [("decor", ["→"])] })).map (·.span) = [⟨1, 2⟩] := by decide +kernel

end BarocoTest.Style.Lexical
