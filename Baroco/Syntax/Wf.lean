import Baroco.Report.Finding
import Baroco.Syntax.Edit
import Baroco.Syntax.View

/-!
# Annotation validation

An annotation of a paragraph is the work of a reader, so the server does not
take it on trust. Validation reports a finding for every fault, at the word
where it occurs. The checks run in this order:

* `SYN-ECHO`: every row has the form of the word at its position.
* `SYN-COVER`: the rows cover every word of the paragraph exactly once, in
  order.
* `SYN-ROOT`: every sentence has exactly one root, that is, one row with head
  0. Head 0 and the relation `root` go together.
* `SYN-CYCLE`: the heads of a sentence form a tree.
* `SYN-LABEL`: every part of speech and every relation is in the closed lists.

The first two checks compare the forms of the rows with the words of the
paragraph through an edit report. If they differ, no row has a reliable
position, so the other checks do not run. An annotation with an error has no
typed rows, so no check reads it.

An annotation without errors keeps its typed rows. Five more checks then report
warnings and notes about them, and the rows stay:

* `SYN-FEAT`: a verb or auxiliary has the feature `VerbForm`, and a finite verb
  has the feature `Tense` (warning).
* `SYN-PUNCT`: a punctuation mark is the head of no word other than a
  punctuation mark (warning).
* `SYN-ESCAPE`: at most 2 words in 100 have the tag `X` or the relation `dep`
  (warning).
* `SYN-NONPROJ`: no arc crosses another arc (note).
* `SYN-LONG`: a sentence has at most 60 words (note).
-/

namespace Baroco.Syntax

open Baroco.Source
open Baroco.Report

/-- The result of validating an annotation of a paragraph. -/
structure Validation where
  /-- The findings, ordered by check and then by word. -/
  findings : List Finding
  /-- The typed rows, if the annotation has no errors. -/
  rows : Option (List Row)

/-- Builds a finding of a syntax-layer check at the words `span` of `block`, for the
annotation by `reader`. -/
private def fault (block : Block) (reader check : String) (span : Span) (message : String)
    (evidence : List (String × Datum)) (repair : String) (severity : Severity := .error) :
    Finding :=
  { check, severity, message, evidence
    place := some ⟨block.id, span⟩
    repairs := [repair]
    readers := [reader] }

/-! ## Row forms -/

/-- The repair for a fault in the forms of the rows. -/
private def coverRepair : String :=
  "Call words for the word table of the paragraph, and give one row to each word."

/-- The rule of `SYN-COVER`, quoted in the text of a finding. -/
private def coverRule : String := "The rows cover each word of the paragraph, in order, once."

/-- Turns an edit between the words of a block and the forms of the rows into a finding. A
row whose form differs from its word is `SYN-ECHO`; a word without a row, or a row without a
word, is `SYN-COVER`. `count` is the number of words in the block. -/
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

/-! ## Heads -/

/-- The repair for a fault in the heads. -/
private def headRepair : String := "Correct the column HEAD of the row."

/-- The `SYN-ROOT` findings for one sentence, given its `rows` and the paragraph number
`first` of its first word. -/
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

/-- The `SYN-ROOT` finding for a head and a label that do not match, since head 0 and the
relation `root` go together. `whose` names the analysis: a word's or an alternative's. A
label that is not a relation gets no finding here, because the label check reports it. -/
private def rootLabelFault (block : Block) (reader : String) (span : Span) (whose : String)
    (head : Nat) (label : String) : Option Finding :=
  let repair := "Correct the head or the relation."
  if (readLabel label).relation.isNone || (head == 0) == (label == "root") then none
  else if head == 0 then
    some <| fault block reader "SYN-ROOT" span
      (s!"{whose} has the head 0, and its relation is \"{label}\". The root of a sentence " ++
       "has the relation root.")
      [("fault", .text "relation"), ("label", .text label)] repair
  else
    some <| fault block reader "SYN-ROOT" span
      (s!"{whose} has the relation root, and its head is the id {head}. Only the root of " ++
       "a sentence has the relation root, and its head is 0.")
      [("fault", .text "head"), ("head", .count head)] repair

/-- The `SYN-ROOT` findings for the labels of the rows of one sentence. -/
private def rootLabelFindings (block : Block) (reader : String) (first : Nat)
    (rows : List RawRow) : List Finding :=
  rows.filterMap fun row =>
    rootLabelFault block reader ⟨first + row.id - 1, first + row.id⟩ "This word" row.head
      row.deprel

/-- The ids on the path up from row `id`: its head, the head of that head, and so on, for at
most `fuel` steps. The path stops at the root and at any id that is not a row. `heads` holds
the head of every row of the sentence, in order. -/
private def ascent (heads : List Nat) (fuel id : Nat) : List Nat :=
  match fuel with
  | 0 => []
  | fuel + 1 =>
    match heads[id - 1]? with
    | some head =>
      if head == 0 || head > heads.length then [] else head :: ascent heads fuel head
    | none => []

/-- The `SYN-CYCLE` findings for one sentence. Every head must be a row of the sentence other
than the row itself, and no row may reach itself by following heads. A cycle gets one
finding, at its first word. -/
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
    own

/-- The repair for a fault in an alternative. -/
private def altRepair : String := "Correct the alternative in the column MISC, or remove it."

/--
The findings for the alternatives of the rows of one sentence.

An alternative gives one word a different head. With that head in place of the
word's own, the heads of the sentence must still form a tree with one root. So
the head of an alternative is a row of the sentence other than the word itself
(`SYN-CYCLE`); an alternative of the root keeps it as the root, no alternative
makes a second root, and head 0 goes with the relation `root` (`SYN-ROOT`); and
the head of an alternative is not below the word (`SYN-CYCLE`). An alternative
gets at most one finding.
-/
private def altFindings (block : Block) (reader : String) (first : Nat) (rows : List RawRow) :
    List Finding :=
  let count := rows.length
  let heads := rows.map (·.head)
  rows.flatMap fun row =>
    let span : Span := ⟨first + row.id - 1, first + row.id⟩
    let withAlt : String := "With an alternative of this word in the place of its head, "
    let oneHead : String := "An alternative gives one other head to one word."
    row.alts.filterMap fun alt =>
      if alt.head > count then
        some <| fault block reader "SYN-CYCLE" span
          (s!"The head of an alternative of this word is the id {alt.head}, and its sentence " ++
           s!"has the ids 1 to {count}.")
          [("fault", .text "outside"), ("head", .count alt.head)] headRepair
      else if alt.head == row.id then
        some <| fault block reader "SYN-CYCLE" span
          "The head of an alternative of this word is the word itself."
          [("fault", .text "self")] headRepair
      else if alt.head == 0 && row.head != 0 then
        some <| fault block reader "SYN-ROOT" span
          s!"{withAlt}the sentence has two roots. {oneHead}"
          [("fault", .text "alt-second")] altRepair
      else if alt.head != 0 && row.head == 0 then
        some <| fault block reader "SYN-ROOT" span
          s!"{withAlt}the sentence has no root. {oneHead}"
          [("fault", .text "alt-none")] altRepair
      else
        (rootLabelFault block reader span "An alternative of this word" alt.head
          alt.relation).orElse fun _ =>
          if alt.head != 0 && (ascent heads count alt.head).contains row.id then
            some <| fault block reader "SYN-CYCLE" span
              (s!"{withAlt}the word is in a cycle of heads: the word with the id {alt.head} " ++
               "is below this word.")
              [("fault", .text "alt-cycle"), ("head", .count alt.head)] altRepair
          else none

/-! ## Labels -/

/-- Advice on relations, quoted in the text of a finding. -/
private def relationRule : String :=
  "Use a universal relation such as nsubj, obj or obl, or a subtype of English such as " ++
  "nsubj:pass."

/-- The `SYN-LABEL` finding for a row with a label that is in no list. -/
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

/-- The `SYN-LABEL` note for a typed row whose label has a subtype that is not in the list, if
there is such a subtype. -/
private def subtypeNote (block : Block) (reader : String) (row : Row) : Option Finding :=
  row.unknownSubtype.map fun subtype =>
    fault block reader "SYN-LABEL" ⟨row.word, row.word + 1⟩
      (s!"The subtype \"{subtype}\" of the relation \"{row.relation.name}\" is not in the " ++
       s!"list of subtypes. The checks read the relation as \"{row.relation.name}\".")
      [("column", .text "DEPREL"), ("subtype", .text subtype)]
      "Use a subtype of the list, or the relation with no subtype." .note

/-! ## Warnings and notes -/

/--
The feature that the row of a verb lacks but must have, with the text of the
finding, if there is one.

A word with the tag `VERB` or `AUX` must have the feature `VerbForm`. A finite
word with the tag `VERB` must have the feature `Tense`, unless it is in the
imperative mood. Auxiliaries need no tense, because a modal auxiliary such as
"can" has none in Universal Dependencies.
-/
private def missingFeature (row : Row) : Option (String × String) :=
  let lacks (word feature values : String) : Option (String × String) :=
    some (feature, s!"The row of this {word} has no feature {feature}. The values of this " ++
      s!"feature are {values}.")
  if row.upos != .verb && row.upos != .aux then none
  else match row.features.get "VerbForm" with
    | none =>
      lacks (if row.upos == .verb then "verb" else "auxiliary") "VerbForm" "Fin, Inf, Part and Ger"
    | some form =>
      if row.upos == .verb && form == "Fin" && (row.features.get "Tense").isNone &&
          row.features.get "Mood" != some "Imp" then
        lacks "finite verb" "Tense" "Past and Pres"
      else none

/-- The `SYN-FEAT` findings: a warning for every verb without the feature `VerbForm` and every
finite verb without the feature `Tense`. -/
private def featFindings (block : Block) (reader : String) (rows : List Row) : List Finding :=
  rows.filterMap fun row => (missingFeature row).map fun (feature, message) =>
    fault block reader "SYN-FEAT" ⟨row.word, row.word + 1⟩ message [("feature", .text feature)]
      "Add the feature to the column FEATS of the row." .warn

/-- The `SYN-PUNCT` findings: a warning for every punctuation mark that is the head of a word.
A punctuation mark may be the head of another punctuation mark. -/
private def punctFindings (block : Block) (reader : String) (rows : List Row) : List Finding :=
  rows.filterMap fun row =>
    if row.upos != .punct then none
    else (rows.find? fun other => other.head == some row.word && other.upos != .punct).map
      fun dependent =>
        fault block reader "SYN-PUNCT" ⟨row.word, row.word + 1⟩
          (s!"This punctuation mark is the head of the word \"{dependent.form}\". Only a " ++
           "punctuation mark can have a punctuation mark as its head.")
          [("dependent", .text dependent.form)] "Give the word a different head." .warn

/-- The most words per 100 words of a paragraph that may have the tag `X` or the relation
`dep`. -/
def escapeLimit : Nat := 2

/-- The `SYN-ESCAPE` findings: a warning if more words of the paragraph than the limit allows
have the tag `X` or the relation `dep`. Such a label means that the reader gave no analysis of
the word. The finding is at the first of these words. -/
private def escapeFindings (block : Block) (reader : String) (rows : List Row) : List Finding :=
  let escaped := rows.filter fun row => row.upos == .x || row.relation == .dep
  match escaped with
  | [] => []
  | first :: _ =>
    if escaped.length * 100 > escapeLimit * rows.length then
      [fault block reader "SYN-ESCAPE" ⟨first.word, first.word + 1⟩
        (s!"Words of this paragraph with the tag X or the relation dep: {escaped.length} of " ++
         s!"{rows.length}. That is more than {escapeLimit} in 100. Such a label gives no " ++
         "analysis of its word.")
        [("words", .count escaped.length), ("of", .count rows.length)]
        "Give each of these words its part of speech and its relation." .warn]
    else []

/-- The `SYN-NONPROJ` findings: a note for every word that has, between itself and its head,
a word that is not below that head. The arc of such a word crosses another arc. -/
private def crossingFindings (block : Block) (reader : String) (rows : List Row) : List Finding :=
  rows.filterMap fun row => row.head.bind fun head =>
    let low := min row.word head
    let between := (rows.drop (low + 1)).take (max row.word head - low - 1)
    (between.find? fun other => !isBelow rows head other.word).map fun other =>
      fault block reader "SYN-NONPROJ" ⟨row.word, row.word + 1⟩
        (s!"The word \"{other.form}\" is between this word and its head, but it is not below " ++
         "that head in the tree. Such a crossing arc is rare in English.")
        [("between", .text other.form)] "Make sure that the head of this word is correct." .note

/-- The most words a sentence can have for its annotation to count as reliable. -/
def longLimit : Nat := 60

/-- The `SYN-LONG` findings: a note for every sentence with more words than the limit. Words
are counted as in the word count of a text, so punctuation marks do not count. `sentences`
holds the span of every sentence. -/
private def longFindings (block : Block) (reader : String) (sentences : List Span) :
    List Finding :=
  sentences.filterMap fun sentence =>
    let count := wordCount ((block.words.drop sentence.start).take (sentence.stop - sentence.start))
    if count > longLimit then
      some <| fault block reader "SYN-LONG" sentence
        (s!"This sentence has {count} words. The annotation of a sentence of more than " ++
         s!"{longLimit} words is less reliable.")
        [("words", .count count)]
        "Divide the sentence in the text, or examine its annotation with more care." .note
    else none

/-! ## Validation -/

/-- Pairs every sentence of an annotation with the paragraph number of its first word. -/
private def withFirst (first : Nat) : List RawSentence → List (Nat × RawSentence)
  | [] => []
  | sentence :: rest => (first, sentence) :: withFirst (first + sentence.rows.length) rest

/--
Validates the annotation `sentences` of `block` by `reader`.

The forms of the rows must match the words of the block. If they do, the
checks of heads, alternatives and labels run over all rows. An annotation
without errors keeps its typed rows, and gets a note for every subtype that is
not in the list plus the warnings and notes of the other checks. In such an
annotation, every alternative still yields a tree with one root when it takes
the place of the head of its word.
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
      rootFindings block reader first sentence.rows ++
      rootLabelFindings block reader first sentence.rows
    let cycles := located.flatMap fun (first, sentence) =>
      cycleFindings block reader first sentence.rows ++
      altFindings block reader first sentence.rows
    let typed := placed.map fun row => (row, row.typed)
    let labels := typed.filterMap fun (row, result) =>
      match result with
      | .error found => some (labelFinding block reader row found)
      | .ok _ => none
    let rows := typed.filterMap fun (_, result) => result.toOption
    match roots ++ cycles ++ labels with
    | [] =>
      let spans := located.map fun (first, sentence) =>
        (⟨first, first + sentence.rows.length⟩ : Span)
      { findings := rows.filterMap (subtypeNote block reader) ++ featFindings block reader rows ++
          punctFindings block reader rows ++ escapeFindings block reader rows ++
          crossingFindings block reader rows ++ longFindings block reader spans
        rows := some rows }
    | errors => { findings := errors, rows := none }

end Baroco.Syntax
