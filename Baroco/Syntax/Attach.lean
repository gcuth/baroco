import Baroco.Report.Finding
import Baroco.Syntax.View

/-!
# Attachment disagreements

A paragraph can carry syntax annotations from two readers: two model sessions,
or a model session and a statistical parser. Where they give a word different
heads, the sentence may be structurally ambiguous: a reader could attach the
word either way. The check `DIFF-ATTACH` reports every such word.

Two readers from the same model share habits, so their agreement says less than
the agreement of a model with a parser. The check compares the annotations of
a pair of readers, and every finding names both.

Punctuation marks get no finding: their heads say nothing about the structure.
-/

namespace Baroco.Syntax

open Baroco.Report
open Baroco.Source

/-- The words that two annotations of one paragraph give different heads, as pairs of the
word's row in the first annotation and its row in the second. Words that either annotation
tags as punctuation are left out. -/
def attachedApart (first second : List Row) : List (Row × Row) :=
  (first.zip second).filter fun (one, other) =>
    one.head != other.head && one.upos != .punct && other.upos != .punct

/-- Describes the head of a row for a reader: the head word's form and number, or a note that
the word is the root of its sentence. -/
private def headText (rows : List Row) (row : Row) : String :=
  match row.head.bind (rowAt rows) with
  | some head => s!"\"{head.form}\" ({head.word})"
  | none => "no head (the root of its sentence)"

/-- The repair suggested by a `DIFF-ATTACH` finding. -/
def attachRepair : String :=
  "Read the sentence in the two ways. If a reader can take it in the two ways, change the " ++
  "sentence so that it has one structure. If one annotation is wrong, send it again with " ++
  "syntax_put."

/-- Computes the `DIFF-ATTACH` findings for two annotations of a block: `rows` by `reader`
and `otherRows` by `other`. Every finding is a note at a word that the two give different
heads, and it rests on both readers. -/
def attachFindings (block : Block) (reader : String) (rows : List Row) (other : String)
    (otherRows : List Row) : List Finding :=
  (attachedApart rows otherRows).map fun (one, two) =>
    let heads := [headText rows one, headText otherRows two]
    { check := "DIFF-ATTACH"
      severity := .note
      place := some ⟨block.id, ⟨one.word, one.word + 1⟩⟩
      message :=
        s!"The readers {reader} and {other} give the word \"{one.form}\" two heads: " ++
        s!"{" and ".intercalate heads}. The structure of the sentence is possibly ambiguous."
      evidence := [("heads", .texts heads)]
      repairs := [attachRepair]
      readers := [reader, other] }

end Baroco.Syntax
