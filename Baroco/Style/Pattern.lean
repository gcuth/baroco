import Baroco.Style.Rule

/-!
# Word pattern detectors

Each detector here is one small function that reads the words of a paragraph and the
lexicon classes. None needs a syntax annotation, so each is an approximation, and the rule
that uses one names the layer that refines its result.
-/

namespace Baroco.Style

open Baroco.Source

/-! ## A form of `do` before `work` -/

/-- The largest number of words between a form of `do` and the word `work`. -/
def workGap : Nat := 3

/--
The number of the word after `work`, if `work` comes after at most `gap` of the words.

Every word in between must contain a letter or digit and must not be a form of `do` or
`not`. In `does not work`, `work` is the verb; in `does not do any work`, the second form of
`do` starts the pattern.
-/
private def workAfter (does nots : List Nat) : Nat → List Word → Option Nat
  | _, [] => none
  | gap, word :: rest =>
    if word.code == codeOfKey "work" then some (word.index + 1)
    else match gap with
      | 0 => none
      | gap + 1 =>
        if word.isLexical && !does.contains word.code && !nots.contains word.code then
          workAfter does nots gap rest
        else none

/-- Hits for the pattern, starting from the first of the words. `does` and `nots` are the
codes of the members of the lexicon classes `do` and `not`. -/
private def doingWorkFrom (does nots : List Nat) (para : ParaId) : List Word → List Hit
  | [] => []
  | word :: rest =>
    let here : List Hit :=
      if does.contains word.code then
        ((workAfter does nots workGap rest).map fun stop =>
          { para, span := ⟨word.index, stop⟩, why := "a form of \"do\" before \"work\"" }).toList
      else []
    here ++ doingWorkFrom does nots para rest

/-- Hits for the pattern "doing work": a form of `do` (the lexicon class `do`), then at most
three words, then the word `work`. A hit starts at the nearest form of `do`. -/
def doingWork (doc : Doc) : List Hit :=
  let does := doc.lexicon.formCodes "do"
  let nots := doc.lexicon.formCodes "not"
  doc.paras.flatMap fun para => doingWorkFrom does nots para.block.id para.words

/-! ## A word of one class directly before a word of another class -/

/-- Hits from the word `first` onwards: each hit is two consecutive words that match one of
`pairs`. Two words that match several pairs yield one hit, for the first matching pair. -/
private def adjacentFrom (pairs : List ((String × List Nat) × (String × List Nat)))
    (para : ParaId) (first : Word) : List Word → List Hit
  | [] => []
  | second :: rest =>
    let found := pairs.find? fun ((_, modifiers), (_, nouns)) =>
      modifiers.contains first.code && nouns.contains second.code
    let here : List Hit := (found.map fun ((modifier, _), (noun, _)) =>
      { para, span := ⟨first.index, second.index + 1⟩
        why := s!"class {modifier} before class {noun}" }).toList
    here ++ adjacentFrom pairs para second rest

/-- Hits for pairs of classes: a word of the first class of a pair directly before a word of
its second class. -/
def adjacent (pairs : List (String × String)) (doc : Doc) : List Hit :=
  let coded := pairs.map fun (modifier, noun) =>
    ((modifier, doc.lexicon.formCodes modifier), (noun, doc.lexicon.formCodes noun))
  doc.paras.flatMap fun para =>
    match para.words with
    | [] => []
    | first :: rest => adjacentFrom coded para.block.id first rest

end Baroco.Style
