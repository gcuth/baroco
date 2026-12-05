import Baroco.Command.SyntaxPut

/-!
# The subcommand `syntax_parse`

`syntax_parse` makes a statistical parser of Universal Dependencies a reader
of the syntax layer (the specification, section 9.6). The executable starts
no process, so a parse has two calls, and the MCP server runs the parser
between them.

The first call names a paragraph and a reader. The response has the words of
the paragraph as CoNLL-U text for a parser, in the field `parse`: a row for
each word with its id and its form, `_` in each other column, and a blank
line after each sentence. The sentences are the provisional sentences of the
paragraph.

The second call has the output of the parser in the field `parsed`. The
parser must keep the sentences and the words that it gets: an output with
another number of sentences or of rows is rejected. The rows of the parser
then get the forms of the words, and they are an annotation of the paragraph
by the reader: the response is the response of `syntax_put` for it. A parser
can be wrong, so the same checks accept or reject its rows (principle P6).
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source
open Baroco.Syntax

/-- The words of each sentence of a paragraph, in order. A sentence with no word is not in
the result. -/
private def sentenceWords (para : Para) : List (List Word) :=
  (para.sentences.map fun span =>
    para.words.filter fun word => span.start ≤ word.index && word.index < span.stop).filter
    (!·.isEmpty)

/-- The words of a paragraph as CoNLL-U text for a parser: for each sentence, a row for each
word with its id in the sentence and its form, and `_` in each other column. A blank line is
between two sentences. -/
def parserInput (para : Para) : String :=
  let lines := (sentenceWords para).map fun words =>
    words.zipIdx.map fun (word, index) => s!"{index + 1}\t{word.form}\t_\t_\t_\t_\t_\t_\t_\t_"
  String.join ((lines.intersperse [""]).flatten.map (· ++ "\n"))

/-- Some numbers as text for a message, such as `4, 3`. -/
private def numbers (counts : List Nat) : String := ", ".intercalate (counts.map toString)

/-- The sentences of the output of a parser as an annotation of a paragraph: each row has
the form of its word, and no alternative, and a sentence has no range line. There is a
message, and no annotation, if the output has another number of sentences than the
paragraph, or if a sentence has another number of rows than it has words. -/
def fitted (para : Para) (sentences : List RawSentence) : Except String (List RawSentence) :=
  let words := sentenceWords para
  let given := sentences.map (·.rows.length)
  let needed := words.map (·.length)
  if given != needed then
    .error <|
      s!"The output of the parser has {counted given.length "sentence"}, with the numbers " ++
      s!"of rows {numbers given}. The paragraph has {counted needed.length "sentence"}, " ++
      s!"with the numbers of words {numbers needed}. A parser must keep the sentences and " ++
      "the words that it gets."
  else
    .ok <| (sentences.zip words).map fun (sentence, own) =>
      { rows := (sentence.rows.zip own).map fun (row, word) =>
          { row with form := word.form, alts := [] }
        ranges := [] }

/-- The subcommand `syntax_parse`. -/
def syntaxParse : Wire.Handler := fun request => do
  let fields ← (Wire.Cursor.top request).object
    ("para" :: "reader" :: "parsed" :: "log" :: "lexicon" :: "syntax" :: Wire.documentFields)
  let document ← fields.document
  let block ← (← fields.required "para").paragraph document
  let reader ← (← fields.required "reader").reader
  let some para := (Doc.of [block] (← fields.lexicon)).paras.find? (!·.words.isEmpty)
    | throw (noWords block)
  match fields.optional "parsed" with
  | none =>
    let words := sentenceWords para
    pure <| Json.mkObj [
      ("para", block.id.toString), ("reader", reader), ("parse", parserInput para),
      ("sentences", words.length), ("rows", para.words.length),
      ("text",
        s!"The words of {block.id} for a parser: {counted words.length "sentence"}, " ++
        s!"{counted para.words.length "row"}. Run the parser on the text of the field " ++
        "\"parse\", and give its output in the field \"parsed\".")]
  | some parsed =>
    let sentences ← match Wire.readConllu (← parsed.string) with
      | .ok sentences => pure sentences
      | .error faults => throw (badConllu parsed.path faults)
    match fitted para sentences with
    | .error message => throw ⟨"parser-output", message⟩
    | .ok rows =>
      annotationResponse fields document block reader parsed.path
        (String.join ((Wire.conlluLines rows).map (· ++ "\n")))

end Baroco.Command
