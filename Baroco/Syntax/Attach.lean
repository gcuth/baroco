import Baroco.Report.Finding
import Baroco.Syntax.View

/-!
# Two annotations of one paragraph

A paragraph can have the syntax annotations of two readers: two model
sessions, or a model session and a statistical parser. Where the two give a
word two heads, the structure of the sentence is possibly ambiguous: a reader
can attach the word in two ways. The check `DIFF-ATTACH` reports each such
word (the specification, section 9.6).

Two readers of one model share habits, so their agreement says less than the
agreement of a model with a parser. The check reads the annotations of each
two readers, and a finding names the two.

A punctuation mark has no finding: its head says nothing about the structure.
-/

namespace Baroco.Syntax

open Baroco.Report
open Baroco.Source

/-- The words to which two annotations of one paragraph give two heads: for each such word,
its row in the first annotation and its row in the second one. A word that one of the
annotations takes as a punctuation mark is not in the result. -/
def attachedApart (first second : List Row) : List (Row × Row) :=
  (first.zip second).filter fun (one, other) =>
    one.head != other.head && one.upos != .punct && other.upos != .punct

/-- The head of a row as text for a reader: the form and the number of the word, or the
fact that the word is the root of its sentence. -/
private def headText (rows : List Row) (row : Row) : String :=
  match row.head.bind (rowAt rows) with
  | some head => s!"\"{head.form}\" ({head.word})"
  | none => "no head (the root of its sentence)"

/-- The repair of a finding of `DIFF-ATTACH`. -/
def attachRepair : String :=
  "Read the sentence in the two ways. If a reader can take it in the two ways, change the " ++
  "sentence so that it has one structure. If one annotation is wrong, send it again with " ++
  "syntax_put."

/-- The findings of `DIFF-ATTACH` for two annotations of the block `block`: the rows `rows`
of the reader `reader`, and the rows `otherRows` of the reader `other`. Each finding is a
note at a word with two heads, and it rests on the two readers. -/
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
