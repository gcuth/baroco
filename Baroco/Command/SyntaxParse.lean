import Baroco.Command.SyntaxPut

/-!
# The `syntax_parse` subcommand

`syntax_parse` lets a statistical Universal Dependencies parser act as a reader of the syntax
layer. The executable starts no process, so a parse takes two calls, and the MCP server runs the
parser between them.

The first call names a paragraph and a reader. The response carries the paragraph's words as
CoNLL-U text for the parser in `parse`: one row per word with its id and form, `_` in every
other column, and a blank line between consecutive sentences. The sentences are the
paragraph's provisional sentences.

The second call carries the parser's output in `parsed`. The parser must keep the sentences and
words that it was given: output with a different number of sentences or rows is rejected. The
parser's rows then take the forms of the words and become the reader's annotation of the
paragraph, and the response is the `syntax_put` response for that annotation. A parser can be
wrong, so the same checks accept or reject its rows (principle P6).
-/

namespace Baroco.Command

open Lean (Json)
open Baroco.Source
open Baroco.Syntax

/-- Words of every sentence of a paragraph, in order. Sentences without words are dropped. -/
private def sentenceWords (para : Para) : List (List Word) :=
  (para.sentences.map fun span =>
    para.words.filter fun word => span.start ≤ word.index && word.index < span.stop).filter
    (!·.isEmpty)

/-- Formats a paragraph's words as CoNLL-U text for a parser: for every sentence, one row per
word with its id in the sentence and its form, and `_` in every other column. A blank line
separates consecutive sentences. -/
def parserInput (para : Para) : String :=
  let lines := (sentenceWords para).map fun words =>
    words.zipIdx.map fun (word, index) => s!"{index + 1}\t{word.form}\t_\t_\t_\t_\t_\t_\t_\t_"
  String.join ((lines.intersperse [""]).flatten.map (· ++ "\n"))

/-- Numbers as text for a message, such as `4, 3`. -/
private def numbers (counts : List Nat) : String := ", ".intercalate (counts.map toString)

/-- Turns a parser's output sentences into an annotation of a paragraph: every row takes the
form of its word and has no alternatives, and no sentence has a range line. Returns an error
message instead if the output has a different number of sentences from the paragraph, or if a
sentence has a different number of rows from its number of words. -/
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

/-- The `syntax_parse` subcommand. -/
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
