import Baroco.Citation
import Baroco.Style.Rule

/-!
# Quotations and the locators of their citations

A citation for a direct quotation must have a locator: a page, a chapter or a
section, as in `[@smith2020, p. 12]` (`Baroco.Citation`).

The words of a direct quotation must be the words of its source. If the
document has the registered text of the source, a rule compares the two.
-/

namespace Baroco.Style

open Baroco.Source

/-- The words that two spans share, if they share a word. -/
private def overlap (first second : Span) : Option Span :=
  let start := max first.start second.start
  let stop := min first.stop second.stop
  if start < stop then some ⟨start, stop⟩ else none

/--
The hits of the quotations whose citation has no locator.

A citation is for a quotation when the two are in one sentence. A sentence
with quoted words and with a citation is a hit if no citation of the sentence
has a locator. The hit is the quoted words of the sentence: those of its first
quotation.
-/
def unlocated (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    let placed := (citations para.block).filterMap fun cite =>
      (sentenceOf para cite).map fun index => (index, cite)
    para.sentences.zipIdx.filterMap fun (sentence, index) =>
      let here := (placed.filter (·.1 == index)).map (·.2)
      match here, para.quoted.filterMap (overlap sentence) with
      | first :: _, span :: _ =>
        if here.any (·.located) then none
        else some { para := para.block.id, span
                    why := s!"the citation @{first.key} has no page or section" }
      | _, _ => none

/-! ## Quoted words and the text of their source -/

/-- Is the word an ellipsis: the character `…`, or two full stops or more with no space
between them? -/
private def isEllipsis (word : Word) : Bool :=
  word.isMark '…' || (2 ≤ word.chars.length && word.chars.all (· == '.'))

/--
The runs of the words of a quotation: the number of each word with a letter or
a digit, in the order of the text, cut at each change that the quotation
marks.

An ellipsis says that the quotation leaves out words of the source, so it ends
a run. Words in square brackets are words that the quotation adds, such as
`[sic]`: they end a run, and they are in no run. A punctuation mark is in no
run, and it ends none.
-/
def quotedRuns (words : List Word) : List (List Nat) :=
  let (runs, last, _) := words.foldl (init := ([], [], false)) fun (runs, run, added) word =>
    if word.isMark '[' then (runs ++ [run], [], true)
    else if word.isMark ']' then (runs, run, false)
    else if added then (runs, run, true)
    else if isEllipsis word then (runs ++ [run], [], false)
    else if word.isLexical then (runs, run ++ [word.code], false)
    else (runs, run, false)
  (runs ++ [last]).filter (!·.isEmpty)

/-- The words of a text after the first place where the words `run` follow each other in
them, if there is such a place. -/
def afterRun (run : List Nat) : List Nat → Option (List Nat)
  | [] => if run.isEmpty then some [] else none
  | word :: rest =>
    if run.isPrefixOf (word :: rest) then some ((word :: rest).drop run.length)
    else afterRun run rest

/-- Are the runs `runs` in the words of a text, in this order, each after the one before
it? -/
def hasRuns : List (List Nat) → List Nat → Bool
  | [], _ => true
  | run :: more, words =>
    match afterRun run words with
    | some rest => hasRuns more rest
    | none => false

/--
The hits of the quotations whose words are not in the registered text of
their source.

A citation is for a quotation when it is in a sentence that has a word of the
quotation: each citation of a block quotation is for it. The rule reads a
quotation if it has a citation, and each source that its citations name has a
registered text. If one of the sources has no registered text, the words can
be the words of that source, so the rule does not read the quotation. The
quotation is a hit if its runs of words (`quotedRuns`) are in the text of none
of its sources, in the order of the quotation. The comparison is of the keys
of the words, so the case of a letter and the punctuation make no difference.
-/
def misquoted (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para =>
    let placed := (citations para.block).filterMap fun cite =>
      (sentenceOf para cite).map fun index => (index, cite.key)
    para.quoted.filterMap fun quotation =>
      let sentences := para.sentences.zipIdx.filterMap fun (sentence, index) =>
        (overlap sentence quotation).map fun _ => index
      let keys := ((placed.filter fun (index, _) => sentences.contains index).map (·.2)).eraseDups
      let runs := quotedRuns <| para.words.filter fun word =>
        quotation.start ≤ word.index && word.index < quotation.stop
      match keys.filterMap fun key => doc.sources.find? (·.key == key) with
      | [] => none
      | first :: more =>
        if more.length + 1 != keys.length || runs.isEmpty ||
            (first :: more).any (fun text => hasRuns runs text.words) then none
        else some { para := para.block.id, span := quotation
                    why := s!"the words are not in the registered text of the source " ++
                           s!"@{first.key}" }

end Baroco.Style
