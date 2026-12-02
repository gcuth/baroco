/-!
# The edit report

A syntax annotation must have one row for each word of its paragraph, with
the form of the word. When it does not, the edit report says which words the
annotation left out, which forms it added and which forms it changed, so that
the annotator can correct the rows.

The report aligns the words of the paragraph with the forms of the rows: it
is a shortest list of edits that makes the forms from the words. An edit
leaves a word out, adds a form, or changes a word. Of two equally short
lists, the report takes the list that keeps more words with their forms. The function is total and
recursive on the structure of its lists, so the kernel evaluates it.

The report follows the token diff of StoryLangLib (`LangLib/Diff.lean`, MIT
licence; see `LICENSES/StoryLangLib.txt`).
-/

namespace Baroco.Syntax

/-- One difference between the words of a paragraph and the forms of the rows. -/
inductive Edit where
  /-- The word with the number `word` has no row. -/
  | missing (word : Nat) (form : String)
  /-- A row with the form `got` is before the word with the number `word`, and it is the row
  of no word. A row after the last word has the number after the last word. -/
  | extra (word : Nat) (got : String)
  /-- The row of the word with the number `word` has the form `got`, and not the form `form`
  of the word. -/
  | changed (word : Nat) (form got : String)
  deriving DecidableEq, Repr

/-- The number of the word of an edit. -/
def Edit.number : Edit → Nat
  | .missing word _ | .extra word _ | .changed word _ _ => word

/-- The costs for the end of the words: with no word left, each form that is left is an
added form. -/
private def lastCosts : List String → List Nat
  | [] => [0]
  | _ :: rest =>
    match lastCosts rest with
    | next :: more => (next + 1) :: next :: more
    | [] => [1]

/--
The costs for one word. `below` holds the costs for the words after it: the
item `j` is the smallest number of edits that makes the forms from `j` on from
the words after this word. The result holds the same for the words from this
word on.
-/
private def wordCosts (word : String) : List String → List Nat → List Nat
  | [], below => [below.headD 0 + 1]
  | form :: rest, below =>
    let right := wordCosts word rest (below.drop 1)
    let changed := (below.drop 1).headD 0 + (if word == form then 0 else 1)
    min changed (min (below.headD 0 + 1) (right.headD 0 + 1)) :: right

/-- The table of costs: for each word, and for the end of the words, its costs. -/
private def costTable (forms : List String) : List String → List (List Nat)
  | [] => [lastCosts forms]
  | word :: rest =>
    match costTable forms rest with
    | below :: more => wordCosts word forms below :: below :: more
    | [] => []

/--
Read the edits from the table. `index` is the number of the first of the words
`words`, `column` is the number of the first of the forms `forms`, and `rows`
holds the costs of these words and of the end. `fuel` is at least the number
of the words and the forms.

Where two lists of edits are equally short, the report leaves a word out or
adds a form before it changes a word. So a word that the two lists have stays
with its form: for `e f` and `f g`, the report says that `e` is missing and
that `g` is added, and not that two words changed.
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

/-- The words and the forms after their common start, with the number of the equal items. -/
private def afterCommonStart : List String → List String → Nat × List String × List String
  | word :: words, form :: forms =>
    if word == form then
      let (count, restWords, restForms) := afterCommonStart words forms
      (count + 1, restWords, restForms)
    else (0, word :: words, form :: forms)
  | words, forms => (0, words, forms)

/-- The largest table of costs that the report makes: the product of the number of words and
the number of forms that are not equal at the two ends. -/
def tableLimit : Nat := 1000000

/--
The edits that make the forms `got` from the words `source`, in the order of
the words. The number of edits is the smallest that there is.

The words that are equal at the start and at the end of the two lists need no
table. If the table for the rest is larger than `limit`, the report has only
the first difference.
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
