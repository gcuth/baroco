import Baroco.Wire.Annotations

/-!
# Tests for `Baroco.Wire.Annotations`
-/

namespace BarocoTest.Wire.Annotations

open Lean (Json)
open Baroco
open Baroco.Source
open Baroco.Wire

/-- A document of three paragraphs. The last one has no word. -/
def document : Document :=
  let source := "It follows.\n\nSo what?\n\n`x`".toList
  { source, parts := layout source, lastId := ⟨3⟩ }

/-- A row of a file with the columns ID, FORM, UPOS, HEAD and DEPREL. -/
def line (id form upos head deprel : String) : String :=
  "\t".intercalate [id, form, form, upos, "_", "_", head, deprel, "_", "_"]

/-- An annotation of the first paragraph. -/
def first : String :=
  "\n".intercalate [line "1" "It" "PRON" "2" "nsubj", line "2" "follows" "NOUN" "0" "root",
    line "3" "." "PUNCT" "2" "punct", ""]

/-- The reader, the paragraph and the text of each annotation in the field `syntax` with the
JSON text `value`, or the code and the message of the rejection. -/
def decoded (value : String) : Except (String × String) (List (String × String × String)) :=
  let request := Json.mkObj [("syntax", (Json.parse value).toOption.getD .null)]
  match (Cursor.top request).anyObject >>= (·.annotations document) with
  | .ok found => .ok (found.map fun item => (item.reader, item.para.toString, item.text))
  | .error rejection => .error (rejection.code, rejection.message)

deriving instance DecidableEq for Except

/-! ## The field `syntax` of a request -/

-- The annotations are in the order of the names of the readers, and then in the order of the
-- paragraphs of the document.
#guard decoded "{\"s1\": {\"p02\": \"b\", \"p01\": \"a\"}, \"parser\": {\"p01\": \"c\"}}" =
  .ok [("parser", "p01", "c"), ("s1", "p01", "a"), ("s1", "p02", "b")]
-- The annotation of a paragraph with no word is not read.
#guard decoded "{\"s1\": {\"p03\": \"b\", \"p01\": \"a\"}}" = .ok [("s1", "p01", "a")]
-- A request with no field, and a reader with no annotation.
#guard decoded "null" = .ok [] && decoded "{}" = .ok [] && decoded "{\"s1\": {}}" = .ok []

#guard decoded "{\"Reader 1\": {\"p01\": \"a\"}}" =
  .error ("bad-request", "The field \"syntax\" has the name \"Reader 1\", which is not the " ++
    "name of a reader: lower-case letters, digits and hyphens, with a letter first, such as " ++
    "\"b1\", and not the word \"intent\".")
#guard decoded "{\"s1\": {\"first\": \"a\"}}" =
  .error ("bad-request", "The field \"syntax.s1\" has the name \"first\", which is not a " ++
    "paragraph id such as \"p01\".")
#guard decoded "{\"s1\": {\"p01\": 1}}" =
  .error ("bad-request", "The field \"syntax.s1.p01\" must be a string.")
#guard decoded "{\"s1\": \"a\"}" =
  .error ("bad-request", "The field \"syntax.s1\" must be an object.")
#guard decoded "[]" = .error ("bad-request", "The field \"syntax\" must be an object.")
-- An annotation of a paragraph that the document does not have is not a fault of the form.
#guard decoded "{\"s1\": {\"p01\": \"a\", \"p09\": \"b\"}}" =
  .error ("unknown-paragraph", "The annotation \"syntax.s1.p09\" is for the paragraph " ++
    "\"p09\", and the version has no such paragraph. The paragraphs are: p01, p02, p03.")

/-! ## The annotations of some blocks -/

/-- The annotation of the paragraph with the number `para` by the reader `reader`, with the
text `text`. -/
def note (reader : String) (para : Nat) (text : String := "") : Annotation :=
  { reader, para := ⟨para⟩, text }

/-- The reader and the paragraph of each annotation that `annotationsFor` gives for the
blocks with the numbers `ids`. -/
def kept (ids : List Nat) (annotations : List Annotation) : List (String × String) :=
  (annotationsFor (document.blocks.filter fun block => ids.contains block.id.number)
    annotations).map fun (annotation, block) => (annotation.reader, block.id.toString)

-- An annotation of no block is not in the result, and each annotation is with its block.
#guard kept [2, 1] [note "s2" 2, note "s1" 3, note "s1" 2, note "s1" 1] =
  [("s1", "p01"), ("s1", "p02"), ("s2", "p02")]
-- A block with no word has no annotation.
#guard kept [1, 2, 3] [note "s1" 3, note "s1" 1] = [("s1", "p01")]
#guard kept [1, 2, 3] [] = [] && kept [] [note "s1" 1] = []

/-! ## The rows of an annotation -/

/-- The first block of the document. -/
def block : Option Block := document.blocks.head?

/-- The number of typed rows of the annotation `text` of the first block, if the annotation
is a correct annotation of the words of the block. -/
def rows (text : String) : Option Nat :=
  block.bind fun found => ((note "s1" 1 text).current found).map (·.rows.length)

/-- The checks of the warnings and of the notes of the annotation `text` of the first
block. -/
def remarks (text : String) : Option (List String) :=
  block.bind fun found => ((note "s1" 1 text).current found).map (·.remarks.map (·.check))

#guard rows first = some 3
-- A warning is no error: the annotation is current, and it has the warning.
#guard rows (first.replace "NOUN" "VERB") = some 3
#guard remarks first = some [] && remarks (first.replace "NOUN" "VERB") = some ["SYN-FEAT"]

-- The current annotations of some blocks are in the order of the readers and then of the
-- blocks. A stale annotation is not one of them.
#guard (currentAnnotations document.blocks
    [note "s2" 1 first, note "s1" 2 first, note "s1" 1 first]).map
    (fun found => (found.reader, found.block.id.toString)) = [("s1", "p01"), ("s2", "p01")]
-- An annotation of other words, an annotation with no tree, and a text that is not CoNLL-U
-- text have no rows.
#guard rows (first.replace "follows" "follow") = none
#guard rows (first.replace "0\troot" "1\tdep") = none
#guard rows "1 It it PRON" = none
#guard rows "" = none

/-! ## The record of an annotation -/

#guard (note "s1" 2 "a\n").toJson.compress = "{\"conllu\":\"a\\n\",\"para\":\"p02\",\"reader\":\"s1\"}"

end BarocoTest.Wire.Annotations
