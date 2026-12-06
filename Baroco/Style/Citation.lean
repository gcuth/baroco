import Baroco.Citation
import Baroco.Style.Rule

/-!
# Quotations and their citations

A citation for a direct quotation must carry a locator, such as a page, chapter or section:
`[@smith2020, p. 12]` (`Baroco.Citation`).

A direct quotation must reproduce the words of its source. If the document has the
registered text of the source, a rule compares the two.
-/

namespace Baroco.Style

open Baroco.Source

/-- The words two spans share, if any. -/
private def overlap (first second : Span) : Option Span :=
  let start := max first.start second.start
  let stop := min first.stop second.stop
  if start < stop then some ⟨start, stop⟩ else none

/--
Hits for quotations whose citation has no locator.

A citation belongs to a quotation when both are in the same sentence. A sentence with quoted
words and at least one citation is a hit if none of its citations has a locator. The hit
covers the quoted words of the first quotation in the sentence.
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

/-! ## Quoted words against the source text -/

/-- Whether the word is an ellipsis: the character `…`, or at least two full stops with no
space between them. -/
private def isEllipsis (word : Word) : Bool :=
  word.isMark '…' || (2 ≤ word.chars.length && word.chars.all (· == '.'))

/--
Splits the words of a quotation into runs: the codes of the words that contain a letter or
digit, in text order, cut wherever the quotation marks a change from its source.

An ellipsis marks words left out of the source, so it ends a run. Words in square brackets,
such as `[sic]`, are added by the quotation: they end a run and belong to none. A
punctuation mark belongs to no run and ends none.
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

/-- The words of a text after the first place where `run` occurs as consecutive words, if it
occurs at all. -/
def afterRun (run : List Nat) : List Nat → Option (List Nat)
  | [] => if run.isEmpty then some [] else none
  | word :: rest =>
    if run.isPrefixOf (word :: rest) then some ((word :: rest).drop run.length)
    else afterRun run rest

/-- Whether the runs occur in the words of a text in order, each after the one before it. -/
def hasRuns : List (List Nat) → List Nat → Bool
  | [], _ => true
  | run :: more, words =>
    match afterRun run words with
    | some rest => hasRuns more rest
    | none => false

/--
Hits for quotations whose words are not in the registered text of their source.

A citation belongs to a quotation when it is in a sentence that contains a word of the
quotation, so every citation in a block quotation belongs to it. The rule checks a quotation
only if it has a citation and every source its citations name has a registered text: if one
source has none, the words may come from that source. The quotation is a hit if the text of
none of its sources contains its runs (`quotedRuns`) in order. The comparison uses the keys
of the words, so letter case and punctuation make no difference.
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
