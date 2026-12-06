import Baroco.Source.Runs
import Baroco.Style.Rule

/-!
# Duplicated text

Two kinds of text count as duplicated:

* A paragraph that shares at least half of its 5-word runs with an earlier paragraph, where
  the same holds for the earlier paragraph. The hit is the later paragraph.
* A run of 12 or more words that appears in the text for the second time. The hit is the
  second occurrence. A paragraph with a hit of the first kind gets no hit of this kind.

A run is a sequence of the keys of words that contain a letter or digit, so punctuation and
capital letters do not hide a copy. The detector compares runs by code (`codeOf` of the keys
joined with spaces), not by text.

The detector sorts the runs of the document, so its time grows as `n log n` in the number of
words.
-/

namespace Baroco.Style

open Baroco.Source

/-- Length in words of the runs by which two paragraphs are compared. -/
def sharedRun : Nat := 5

/-- Minimum length in words of a repeated run that counts as duplicated text. -/
def repeatedRun : Nat := 12

/-- The keys, as characters, of the words in a paragraph that contain a letter or digit. -/
private def keysOf (para : Para) : List (List Char) :=
  (para.words.filter Word.isLexical).map fun word => keyChars word.chars

/-- The code of every run of `size` consecutive keys: the code of the keys joined with
spaces. -/
private def runCodes (size : Nat) (keys : List (List Char)) : List Nat :=
  (runsOf size keys).map fun run => codeOf (List.intercalate [' '] run)

/-! ## Paragraphs that share 5-word runs -/

/-- Hits for a list of paragraphs, each paired with its distinct 5-word runs. `earlier` holds
the paragraphs before them. A paragraph is a hit against the first earlier paragraph with
which it shares at least half of the runs of each. -/
private def sharingFrom (earlier : List (ParaId × List Nat)) :
    List (Para × List Nat) → List Hit
  | [] => []
  | (para, runs) :: rest =>
    let found := earlier.findSome? fun (id, others) =>
      let common := shared (runs.length + others.length) runs others
      if 0 < common && 2 * common ≥ max runs.length others.length then some (id, common) else none
    let here : List Hit := (found.map fun (id, common) =>
      { para := para.block.id, span := ⟨0, para.words.length⟩
        why := s!"shares {common} runs of {sharedRun} words with {id}" }).toList
    here ++ sharingFrom (earlier ++ [(para.block.id, runs)]) rest

/-! ## A 12-word run that appears a second time -/

/-- A run of words in a document: its text, the number of its paragraph, and the position of
its first word among the words of the paragraph that contain a letter or digit. -/
private structure Run where
  /-- Code of the keys of the words, joined with spaces. -/
  code : Nat
  /-- Number of the paragraph, counting from 0. -/
  para : Nat
  /-- Position of the first word. -/
  place : Nat

/-- Every run that repeats an earlier one, paired with the first run that has the same text.
The runs are sorted by text, and `origin` is the first run with the current text. -/
private def repeatsFrom (origin : Run) : List Run → List (Run × Run)
  | [] => []
  | run :: rest =>
    if run.code == origin.code then (run, origin) :: repeatsFrom origin rest
    else repeatsFrom run rest

/-- Merges the repeated runs of one paragraph into stretches: runs at consecutive positions
form one stretch, from position `first` to position `last`. `origin` is the first occurrence
in the text of the first run of the stretch. -/
private def stretchesFrom (first last : Nat) (origin : Run) :
    List (Run × Run) → List (Nat × Nat × Run)
  | [] => [(first, last, origin)]
  | (run, source) :: rest =>
    if run.place == last + 1 then stretchesFrom first run.place origin rest
    else (first, last, origin) :: stretchesFrom run.place run.place source rest

/-- Hits for repeated runs in the paragraph `para`, whose number is `number`. -/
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

/-- Hits for duplicated text: paragraphs that share at least half of their 5-word runs with an
earlier paragraph, and runs of 12 or more words that appear a second time. -/
def duplicates (doc : Doc) : List Hit :=
  let sharing := sharingFrom [] <| doc.paras.map fun para =>
    (para, distinctSorted (runCodes sharedRun (keysOf para)))
  let runs := doc.paras.zipIdx.flatMap fun (para, number) =>
    (runCodes repeatedRun (keysOf para)).zipIdx.map fun (code, place) =>
      ({ code, para := number, place } : Run)
  let repeats := match sortBy (fun first second => first.code < second.code) runs with
    | [] => []
    | first :: rest => repeatsFrom first rest
  let ids := doc.paras.map (·.block.id)
  let repeated := doc.paras.zipIdx.flatMap fun (para, number) =>
    if sharing.any (·.para == para.block.id) then [] else repeatedIn ids repeats para number
  sharing ++ repeated

end Baroco.Style
