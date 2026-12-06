/-!
# Edit report

A syntax annotation must have one row for each word of its paragraph, and each
row repeats the form of its word. When an annotation breaks this rule, the edit
report lists the words it left out, the forms it added and the forms it
changed, so that the annotator can correct the rows.

The report aligns the words of the paragraph with the forms of the rows as a
shortest list of edits that turns the words into the forms. An edit drops a
word, adds a form, or changes a word. Between two equally short lists, the
report prefers the one that keeps more words matched with their forms. Every
function here is total and structurally recursive, so the kernel can evaluate
it.

The report follows the token diff of StoryLangLib (`LangLib/Diff.lean`, MIT
licence; see `LICENSES/StoryLangLib.txt`).
-/

namespace Baroco.Syntax

/-- One difference between the words of a paragraph and the forms in its rows. -/
inductive Edit where
  /-- Word number `word` has no row. -/
  | missing (word : Nat) (form : String)
  /-- A row with the form `got` belongs to no word and comes before word number `word`. A row
  after the last word takes the number one past the last word. -/
  | extra (word : Nat) (got : String)
  /-- The row of word number `word` has the form `got` instead of the word's form `form`. -/
  | changed (word : Nat) (form got : String)
  deriving DecidableEq, Repr

/-- Number of the word that an edit refers to. -/
def Edit.number : Edit → Nat
  | .missing word _ | .extra word _ | .changed word _ _ => word

/-- The cost row after the last word: with no words left, every remaining form is an added
form. -/
private def lastCosts : List String → List Nat
  | [] => [0]
  | _ :: rest =>
    match lastCosts rest with
    | next :: more => (next + 1) :: next :: more
    | [] => [1]

/--
Computes the cost row for one word. In `below`, the row for the words after
it, item `j` is the least number of edits that turns those words into the forms
from `j` on. The result holds the same costs for the words from this word on.
-/
private def wordCosts (word : String) : List String → List Nat → List Nat
  | [], below => [below.headD 0 + 1]
  | form :: rest, below =>
    let right := wordCosts word rest (below.drop 1)
    let changed := (below.drop 1).headD 0 + (if word == form then 0 else 1)
    min changed (min (below.headD 0 + 1) (right.headD 0 + 1)) :: right

/-- The cost table: one row for each word, then a last row for the end of the words. -/
private def costTable (forms : List String) : List String → List (List Nat)
  | [] => [lastCosts forms]
  | word :: rest =>
    match costTable forms rest with
    | below :: more => wordCosts word forms below :: below :: more
    | [] => []

/--
Reads the edits off the table. `index` is the number of the first word in
`words`, `column` is the number of the first form in `forms`, and `rows` holds
the cost rows for these words and for the end. `fuel` must be at least the
number of words plus the number of forms.

Where two edit lists are equally short, the report drops a word or adds a form
before it changes a word. So a word that occurs in both lists stays matched
with its form: for `e f` and `f g`, the report says that `e` is missing and
`g` is added, not that two words changed.
-/
private def readEdits (fuel index column : Nat) (words forms : List String)
    (rows : List (List Nat)) : List Edit :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    let here := ((rows.headD []).drop column).headD 0
    let below := (rows.drop 1).headD []
    let across := (below.drop (column + 1)).headD 0
    match words, forms with
    | [], [] => []
    | [], form :: laterForms =>
      .extra index form :: readEdits fuel index (column + 1) [] laterForms rows
    | word :: laterWords, [] =>
      .missing index word :: readEdits fuel (index + 1) column laterWords [] (rows.drop 1)
    | word :: laterWords, form :: laterForms =>
      if word == form && here == across then
        readEdits fuel (index + 1) (column + 1) laterWords laterForms (rows.drop 1)
      else if here == (below.drop column).headD 0 + 1 then
        .missing index word :: readEdits fuel (index + 1) column laterWords forms (rows.drop 1)
      else if here == ((rows.headD []).drop (column + 1)).headD 0 + 1 then
        .extra index form :: readEdits fuel index (column + 1) words laterForms rows
      else
        .changed index word form ::
          readEdits fuel (index + 1) (column + 1) laterWords laterForms (rows.drop 1)

/-- Strips the common start of two lists, and returns its length with what remains of each
list. -/
private def afterCommonStart : List String → List String → Nat × List String × List String
  | word :: words, form :: forms =>
    if word == form then
      let (count, restWords, restForms) := afterCommonStart words forms
      (count + 1, restWords, restForms)
    else (0, word :: words, form :: forms)
  | words, forms => (0, words, forms)

/-- The largest cost table the report builds, measured as the number of words times the number
of forms left once the matching items at both ends are removed. -/
def tableLimit : Nat := 1000000

/--
Computes a shortest list of edits that turns the words `source` into the forms
`got`, in word order.

Items that match at the start and at the end of both lists need no table. If
the table for the rest would be larger than `limit`, the result holds only the
first difference.
-/
def edits (source got : List String) (limit : Nat := tableLimit) : List Edit :=
  let (start, words, forms) := afterCommonStart source got
  let (ending, _, _) := afterCommonStart words.reverse forms.reverse
  let middleWords := words.take (words.length - ending)
  let middleForms := forms.take (forms.length - ending)
  if middleWords.length * middleForms.length > limit then
    match middleWords, middleForms with
    | word :: _, form :: _ => [.changed start word form]
    | word :: _, [] => [.missing start word]
    | [], form :: _ => [.extra start form]
    | [], [] => []
  else
    readEdits (middleWords.length + middleForms.length) start 0 middleWords middleForms
      (costTable middleForms middleWords)

end Baroco.Syntax
