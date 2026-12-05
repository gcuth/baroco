import Baroco.Style.Rule

/-!
# Detectors for patterns of words

A structural rule is one small function. The detectors here read the words of
a paragraph and the classes of the lexicon. They need no syntax annotation, so
each of them is an approximation: the rule that uses one says which layer
refines its result.
-/

namespace Baroco.Style

open Baroco.Source

/-! ## A form of `do` before `work` -/

/-- The largest number of words between a form of `do` and the word `work`. -/
def workGap : Nat := 3

/--
The number of the word after `work`, when `work` comes after at most `gap` of
the words.

A word between has a letter or a digit, and it is not a form of `do` and not a
form of `not`. In `does not work`, the word `work` is the verb, and in `does
not do any work`, the second form of `do` starts the pattern.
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

/-- The hits of the pattern from the first of `words` on. `does` and `nots` are the numbers
of the members of the classes `do` and `not` of the lexicon. -/
private def doingWorkFrom (does nots : List Nat) (para : ParaId) : List Word → List Hit
  | [] => []
  | word :: rest =>
    let here : List Hit :=
      if does.contains word.code then
        ((workAfter does nots workGap rest).map fun stop =>
          { para, span := ⟨word.index, stop⟩, why := "a form of \"do\" before \"work\"" }).toList
      else []
    here ++ doingWorkFrom does nots para rest

/-- The hits of the pattern "doing work": a form of `do` (the class `do` of the lexicon), then
at most three words, then the word `work`. A hit starts at the nearest form of `do`. -/
def doingWork (doc : Doc) : List Hit :=
  let does := doc.lexicon.formCodes "do"
  let nots := doc.lexicon.formCodes "not"
  doc.paras.flatMap fun para => doingWorkFrom does nots para.block.id para.words

/-! ## A word of one class directly before a word of another class -/

/-- The hits for the word `first` and the words after it: each hit is two words that follow
each other and match one of `pairs`. Two words that match more than one pair give one hit,
for the first of these pairs. -/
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

/-- The hits of pairs of classes: a word of the first class of a pair directly before a word
of the second class of the pair. -/
def adjacent (pairs : List (String × String)) (doc : Doc) : List Hit :=
  let coded := pairs.map fun (modifier, noun) =>
    ((modifier, doc.lexicon.formCodes modifier), (noun, doc.lexicon.formCodes noun))
  doc.paras.flatMap fun para =>
    match para.words with
    | [] => []
    | first :: rest => adjacentFrom coded para.block.id first rest

end Baroco.Style
