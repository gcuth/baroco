import Baroco.Report.Finding
import Baroco.Syntax.Edit
import Baroco.Syntax.Row

/-!
# The validation of a syntax annotation

An annotation of a paragraph is the work of a reader, so the server does not
take it on trust. The validation gives a finding for each fault, with the
word of the fault. The checks run in an order, and each check has a name:

* `SYN-ECHO`: each row has the form of the word at its place.
* `SYN-COVER`: the rows cover each word of the paragraph, in order, once.
* `SYN-ROOT`: each sentence has one root.
* `SYN-CYCLE`: the heads of a sentence make a tree.
* `SYN-LABEL`: each part of speech and each relation is in the closed lists.

The first two checks compare the forms of the rows with the words of the
paragraph by an edit report. If the two are not the same, a row has no sure
place, so the other checks do not run. An annotation with an error has no
typed rows: no check reads it.
-/

namespace Baroco.Syntax

open Baroco.Source
open Baroco.Report

/-- The result of the validation of an annotation of a paragraph. -/
structure Validation where
  /-- The findings, in the order of the checks and then of the words. -/
  findings : List Finding
  /-- The typed rows, if the annotation has no error. -/
  rows : Option (List Row)

/-- The repair for a fault of the forms of the rows. -/
private def coverRepair : String :=
  "Call words for the word table of the paragraph, and give one row to each word."

/-- A finding of a check of the syntax layer at the words `span` of the block `block`, for
the annotation of the reader `reader`. -/
private def fault (block : Block) (reader check : String) (span : Span) (message : String)
    (evidence : List (String × Datum)) (repair : String) (severity : Severity := .error) :
    Finding :=
  { check, severity, message, evidence
    place := some ⟨block.id, span⟩
    repairs := [repair]
    readers := [reader] }

/-- The rule of the check `SYN-COVER`, for the text of a finding. -/
private def coverRule : String := "The rows cover each word of the paragraph, in order, once."

/-- The findings for the edits between the words of a block and the forms of the rows. A
form that is not the form of its word is `SYN-ECHO`. A word with no row, and a row of no
word, are `SYN-COVER`. `count` is the number of words of the block. -/
private def echoFindings (block : Block) (reader : String) (count : Nat) (edit : Edit) :
    Finding :=
  match edit with
  | .changed word form got =>
    fault block reader "SYN-ECHO" ⟨word, word + 1⟩
      (s!"The row of this word has the form \"{got}\", and the word is \"{form}\". A row has " ++
       "the form of its word, character for character.")
      [("got", .text got)] coverRepair
  | .missing word _ =>
    fault block reader "SYN-COVER" ⟨word, word + 1⟩ s!"This word has no row. {coverRule}"
      [("fault", .text "missing")] coverRepair
  | .extra word got =>
    if word < count then
      fault block reader "SYN-COVER" ⟨word, word + 1⟩
        (s!"A row with the form \"{got}\" is before this word, and the paragraph has no such " ++
         s!"word there. {coverRule}")
        [("fault", .text "extra"), ("got", .text got)] coverRepair
    else
      fault block reader "SYN-COVER" ⟨count - 1, count⟩
        (s!"A row with the form \"{got}\" is after the last word of the paragraph. {coverRule}")
        [("fault", .text "after"), ("got", .text got)] coverRepair

/-- The repair for a fault of the heads. -/
private def headRepair : String := "Correct the column HEAD of the row."

/-- The findings of `SYN-ROOT` for one sentence: the rows `rows` of the sentence, whose first
word has the number `first` in the paragraph. -/
private def rootFindings (block : Block) (reader : String) (first : Nat) (rows : List RawRow) :
    List Finding :=
  match rows.filter (·.head == 0) with
  | [] =>
    if rows.isEmpty then [] else
      [fault block reader "SYN-ROOT" ⟨first, first + rows.length⟩
        "This sentence has no root. One row of a sentence has the head 0."
        [("fault", .text "none")] headRepair]
  | root :: more => more.map fun row =>
      fault block reader "SYN-ROOT" ⟨first + row.id - 1, first + row.id⟩
        (s!"This word and the word \"{root.form}\" before it have the head 0. A sentence has " ++
         "one root.")
        [("fault", .text "second")] headRepair

/-- The ids on the way from the head of the row `id` up: the head, the head of the head, and
so on, for `fuel` steps at most. The way ends at the root and at an id that is no row.
`heads` holds the head of each row of the sentence, in order. -/
private def ascent (heads : List Nat) (fuel id : Nat) : List Nat :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    match heads[id - 1]? with
    | some head =>
      if head == 0 || head > heads.length then [] else head :: ascent heads fuel head
    | none => []

/-- The findings of `SYN-CYCLE` for one sentence. A head is a row of the sentence and not the
row itself, the head of an alternative too, and no row is its own head after some steps. A
cycle gives one finding, at its first word. -/
private def cycleFindings (block : Block) (reader : String) (first : Nat) (rows : List RawRow) :
    List Finding :=
  let count := rows.length
  let heads := rows.map (·.head)
  let at_ (row : RawRow) : Span := ⟨first + row.id - 1, first + row.id⟩
  rows.flatMap fun row =>
    let outside (whose : String) (head : Nat) : Finding :=
      fault block reader "SYN-CYCLE" (at_ row)
        (s!"The head of {whose} is the id {head}, and its sentence has the ids 1 to {count}.")
        [("fault", .text "outside"), ("head", .count head)] headRepair
    let itself (whose : String) : Finding :=
      fault block reader "SYN-CYCLE" (at_ row) s!"The head of {whose} is the word itself."
        [("fault", .text "self")] headRepair
    let way := ascent heads count row.id
    let cycle := (way.takeWhile (· != row.id)) ++ [row.id]
    let own :=
      if row.head > count then [outside "this word" row.head]
      else if row.head == row.id then [itself "this word"]
      else if way.contains row.id && cycle.all (· ≥ row.id) then
        let forms := (row.id :: way.takeWhile (· != row.id)).filterMap fun id =>
          (rows[id - 1]?).map fun member => s!"\"{member.form}\""
        [fault block reader "SYN-CYCLE" (at_ row)
          (s!"This word is in a cycle of heads: {", ".intercalate forms}. The heads of a " ++
           "sentence make a tree with one root.")
          [("fault", .text "cycle"), ("words", .texts forms)] headRepair]
      else []
    own ++ row.alts.filterMap fun alt =>
      if alt.head > count then some (outside "an alternative of this word" alt.head)
      else if alt.head == row.id then some (itself "an alternative of this word")
      else none

/-- The words about the relations for the text of a finding. -/
private def relationRule : String :=
  "Use a universal relation such as nsubj, obj or obl, or a subtype of English such as " ++
  "nsubj:pass."

/-- The finding of `SYN-LABEL` for a row with a label that is in no list. -/
private def labelFinding (block : Block) (reader : String) (placed : Placed)
    (found : LabelFault) : Finding :=
  let span : Span := ⟨placed.word, placed.word + 1⟩
  let repair := "Correct the label of the row."
  match found with
  | .tag text =>
    fault block reader "SYN-LABEL" span
      (s!"The part of speech \"{text}\" is not one of the 17 tags of Universal Dependencies: " ++
       s!"{", ".intercalate (Upos.all.map (·.name))}.")
      [("column", .text "UPOS"), ("label", .text text)] repair
  | .relation text =>
    fault block reader "SYN-LABEL" span
      (s!"The relation \"{text}\" is not a relation of Universal Dependencies. {relationRule}")
      [("column", .text "DEPREL"), ("label", .text text)] repair
  | .altRelation text =>
    fault block reader "SYN-LABEL" span
      (s!"The relation \"{text}\" of an alternative is not a relation of Universal " ++
       s!"Dependencies. {relationRule}")
      [("column", .text "MISC"), ("label", .text text)] repair

/-- The note of `SYN-LABEL` for a typed row whose label has a subtype that is not in the
list, or no note. -/
private def subtypeNote (block : Block) (reader : String) (row : Row) : Option Finding :=
  row.unknownSubtype.map fun subtype =>
    fault block reader "SYN-LABEL" ⟨row.word, row.word + 1⟩
      (s!"The subtype \"{subtype}\" of the relation \"{row.relation.name}\" is not in the " ++
       s!"list of subtypes. The checks read the relation as \"{row.relation.name}\".")
      [("column", .text "DEPREL"), ("subtype", .text subtype)]
      "Use a subtype of the list, or the relation with no subtype." .note

/-- The sentences of an annotation, each with the number of its first word in the
paragraph. -/
private def withFirst (first : Nat) : List RawSentence → List (Nat × RawSentence)
  | [] => []
  | sentence :: rest => (first, sentence) :: withFirst (first + sentence.rows.length) rest

/--
The validation of the annotation `sentences` of the block `block` by the
reader `reader`.

The forms of the rows must be the words of the block. If they are, the checks
of the heads and of the labels run, each for all rows. An annotation with no
error has its typed rows, and a note for each subtype that is not in the list.
-/
def validate (block : Block) (reader : String) (sentences : List RawSentence) : Validation :=
  let words := block.words.map (·.form)
  let placed := place sentences
  match edits words (placed.map (·.row.form)) with
  | first :: more =>
    { findings := (first :: more).map (echoFindings block reader words.length), rows := none }
  | [] =>
    let located := withFirst 0 sentences
    let roots := located.flatMap fun (first, sentence) =>
      rootFindings block reader first sentence.rows
    let cycles := located.flatMap fun (first, sentence) =>
      cycleFindings block reader first sentence.rows
    let typed := placed.map fun row => (row, row.typed)
    let labels := typed.filterMap fun (row, result) =>
      match result with
      | .error found => some (labelFinding block reader row found)
      | .ok _ => none
    let rows := typed.filterMap fun (_, result) => result.toOption
    match roots ++ cycles ++ labels with
    | [] => { findings := rows.filterMap (subtypeNote block reader), rows := some rows }
    | errors => { findings := errors, rows := none }

end Baroco.Syntax
