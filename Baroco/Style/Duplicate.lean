import Baroco.Style.Rule

/-!
# The detector of duplicated text

Two kinds of text count as duplicated:

* A paragraph that shares half or more of its runs of 5 words with an earlier
  paragraph, where the same is true for the earlier paragraph. The hit is the
  later paragraph.
* A run of 12 words or more that is in the text for the second time. The hit
  is the second place. A paragraph with a hit of the first kind gives no hit
  of this kind.

A run of words is a run of the keys of the words with a letter or a digit, so
punctuation marks and capital letters do not hide a copy.

The detector sorts the runs of words of a document, so that its time grows as
`n log n` with the number of words.
-/

namespace Baroco.Style

open Baroco.Source

/-- The number of words of a run that two paragraphs can share. -/
def sharedRun : Nat := 5

/-- The smallest number of words of a run that is duplicated text where it is repeated. -/
def repeatedRun : Nat := 12

/-- Each run of `size` items that follow each other, as one text with spaces between the
items. -/
def grams (size : Nat) : List String → List String
  | [] => []
  | item :: rest =>
    let run := (item :: rest).take size
    if run.length == size then " ".intercalate run :: grams size rest else []

/-- A sorted list without the items that repeat the item before them. -/
private def dropRepeats : List String → List String
  | first :: second :: rest =>
    if first == second then dropRepeats (second :: rest) else first :: dropRepeats (second :: rest)
  | items => items

/-- The distinct items of a list, in the order of the texts. -/
def distinctSorted (items : List String) : List String :=
  dropRepeats (sortBy (· < ·) items)

/-- The number of items that two sorted lists of distinct items share. `fuel` is at least the
number of items of the two lists. -/
def shared : Nat → List String → List String → Nat
  | fuel + 1, first :: more, second :: others =>
    if first == second then 1 + shared fuel more others
    else if first < second then shared fuel more (second :: others)
    else shared fuel (first :: more) others
  | _, _, _ => 0

/-- The keys of the words of a paragraph that have a letter or a digit. -/
private def keysOf (para : Para) : List String :=
  (para.words.filter Word.isLexical).map (·.key)

/-! ## Paragraphs that share runs of 5 words -/

/-- The hits for some paragraphs, each with its distinct runs of 5 words. `earlier` holds the
paragraphs before them. A paragraph gives a hit with the first earlier paragraph with which
it shares half or more of the runs of each of the two. -/
private def sharingFrom (earlier : List (ParaId × List String)) :
    List (Para × List String) → List Hit
  | [] => []
  | (para, runs) :: rest =>
    let found := earlier.findSome? fun (id, others) =>
      let common := shared (runs.length + others.length) runs others
      if 0 < common && 2 * common ≥ max runs.length others.length then some (id, common) else none
    let here : List Hit := (found.map fun (id, common) =>
      { para := para.block.id, span := ⟨0, para.words.length⟩
        why := s!"shares {common} runs of {sharedRun} words with {id}" }).toList
    here ++ sharingFrom (earlier ++ [(para.block.id, runs)]) rest

/-! ## A run of 12 words that is in the text for the second time -/

/-- A run of words of a document: its text, the number of its paragraph in the document, and
the place of its first word among the words of the paragraph that have a letter or a digit. -/
private structure Run where
  /-- The keys of the words, with spaces between them. -/
  text : String
  /-- The number of the paragraph. The first paragraph has the number 0. -/
  para : Nat
  /-- The place of the first word. -/
  place : Nat

/-- The runs that are in the text for the second time or later, each with the first run that
has its text. The runs are sorted by text, and `origin` is the first run of the current
text. -/
private def repeatsFrom (origin : Run) : List Run → List (Run × Run)
  | [] => []
  | run :: rest =>
    if run.text == origin.text then (run, origin) :: repeatsFrom origin rest
    else repeatsFrom run rest

/-- The repeated runs of one paragraph as stretches: runs at places that follow each other
are one stretch, from the place `first` to the place `last`. `origin` is the first place in
the text of the first run of the stretch. -/
private def stretchesFrom (first last : Nat) (origin : Run) :
    List (Run × Run) → List (Nat × Nat × Run)
  | [] => [(first, last, origin)]
  | (run, source) :: rest =>
    if run.place == last + 1 then stretchesFrom first run.place origin rest
    else (first, last, origin) :: stretchesFrom run.place run.place source rest

/-- The hits of repeated runs in the paragraph `para`, which has the number `number`. -/
private def repeatedIn (ids : List ParaId) (repeats : List (Run × Run)) (para : Para)
    (number : Nat) : List Hit :=
  let here := sortBy (fun first second => first.1.place < second.1.place)
    (repeats.filter (·.1.para == number))
  let indexes := (para.words.filter Word.isLexical).map (·.index)
  match here with
  | [] => []
  | (run, origin) :: rest =>
    (stretchesFrom run.place run.place origin rest).filterMap fun (first, last, source) =>
      match indexes[first]?, indexes[last + repeatedRun - 1]?, ids[source.para]? with
      | some start, some stop, some id =>
        some { para := para.block.id, span := ⟨start, stop + 1⟩
               why := s!"a run of {last - first + repeatedRun} words repeats words of {id}" }
      | _, _, _ => none

/-- The hits of duplicated text: a paragraph that shares half or more of its runs of 5 words
with an earlier paragraph, and a run of 12 words or more that is in the text for the second
time. -/
def duplicates (doc : Doc) : List Hit :=
  let sharing := sharingFrom [] <| doc.paras.map fun para =>
    (para, distinctSorted (grams sharedRun (keysOf para)))
  let runs := doc.paras.zipIdx.flatMap fun (para, number) =>
    (grams repeatedRun (keysOf para)).zipIdx.map fun (text, place) =>
      ({ text, para := number, place } : Run)
  let repeats := match sortBy (fun first second => first.text < second.text) runs with
    | [] => []
    | first :: rest => repeatsFrom first rest
  let ids := doc.paras.map (·.block.id)
  let repeated := doc.paras.zipIdx.flatMap fun (para, number) =>
    if sharing.any (·.para == para.block.id) then [] else repeatedIn ids repeats para number
  sharing ++ repeated

end Baroco.Style
