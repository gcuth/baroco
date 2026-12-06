import Baroco.Syntax.Row

/-!
# CoNLL-U text

A syntax annotation arrives as CoNLL-U text, one file per paragraph. Each row is one word: ten
columns separated by tabs. A blank line ends a sentence, and word ids restart at 1 in every
sentence. A line that starts with `#` is a comment. A range line such as `2-3` holds the form
of a token that is two words, such as `doesn't`.

This module parses the text into raw rows (`Baroco/Syntax/Row.lean`): the columns as text,
except that ID and HEAD become numbers and FEATS becomes a feature list. It knows nothing of
the paragraph's words or of the lists of parts of speech and relations; the syntax-layer
checks compare the rows with those. A malformed line is reported with its line number, and
the parser reports every such line, not only the first.

A reader can give a second analysis of a word in the MISC column:
`Alt=<head>:<relation>:<live|remote>`.
-/

namespace Baroco.Wire

open Baroco.Syntax

/-- A malformed line in a CoNLL-U text. -/
structure ConlluFault where
  /-- Line number, counting from 1. -/
  line : Nat
  /-- What is wrong, and how to correct it. -/
  message : String
  deriving DecidableEq, Repr

/-- Number of columns in a row. -/
def columnCount : Nat := 10

/-- Parses one alternative from the text after `Alt=`. The head comes before the first colon
and `live` or `remote` after the last one; the relation between them may contain colons. -/
private def readAlt (text : String) : Option RawAlt :=
  match text.splitOn ":" with
  | head :: rest =>
    match rest.reverse with
    | status :: relation =>
      let label := ":".intercalate relation.reverse
      if label.isEmpty || !(status == "live" || status == "remote") then none
      else head.toNat?.map fun number => { head := number, relation := label, live := status == "live" }
    | [] => none
  | [] => none

/-- Parses the alternatives in the MISC column, or returns the first malformed `Alt=` item.
Items of other kinds are ignored. -/
private def readAlts (misc : String) : Except String (List RawAlt) :=
  ((misc.splitOn "|").filter (·.startsWith "Alt=")).mapM fun item =>
    match readAlt (item.drop 4).toString with
    | some alt => pure alt
    | none => throw item

/-- Content of the ID column. -/
private inductive Id where
  /-- The id of a word. -/
  | word (id : Nat)
  /-- The id range of a token of at least two words. -/
  | range (first last : Nat)
  /-- The id of an empty node, which an annotation must not contain. -/
  | emptyNode
  /-- Not a valid id. -/
  | none

/-- Parses the ID column. -/
private def readId (text : String) : Id :=
  match text.toNat? with
  | some id => .word id
  | none =>
    match text.splitOn "-", text.splitOn "." with
    | [first, last], _ =>
      match first.toNat?, last.toNat? with
      | some low, some high => .range low high
      | _, _ => .none
    | _, [whole, part] => if whole.toNat?.isSome && part.toNat?.isSome then .emptyNode else .none
    | _, _ => .none

/-- Kind of a CoNLL-U line. -/
private inductive Line where
  /-- A blank line: the end of a sentence. -/
  | blank
  /-- A comment. -/
  | comment
  /-- The row of the word with the id `row.id`. -/
  | word (row : RawRow)
  /-- A range line. -/
  | range (range : RawRange)
  /-- A malformed line, with the message that explains the fault. -/
  | fault (message : String)

/-- Parses one line. `number` is its line number. -/
private def readLine (number : Nat) (text : String) : Line :=
  if text.trimAscii.isEmpty then .blank
  else if text.startsWith "#" then .comment
  else
    match text.splitOn "\t" with
    | [id, form, lemma, upos, _, feats, head, deprel, _, misc] =>
      match readId id with
      | .none =>
        .fault <| s!"The id \"{id}\" must be a number such as 3, or a range such as 3-4 for a " ++
          "token of two words."
      | .emptyNode =>
        .fault s!"The id \"{id}\" is the id of an empty node. An annotation has no empty nodes."
      | .range first last =>
        if form.isEmpty then .fault "The column FORM is empty."
        else .range { line := number, first, last, form }
      | .word wordId =>
        if form.isEmpty then .fault "The column FORM is empty."
        else if lemma.isEmpty then .fault "The column LEMMA is empty."
        else match head.toNat?, readFeatures feats, readAlts misc with
          | none, _, _ =>
            .fault <| s!"The head \"{head}\" must be the id of a row of the sentence, or 0 for " ++
              "the root."
          | _, none, _ =>
            .fault <| s!"The column FEATS \"{feats}\" must be \"_\" or features with \"|\" " ++
              "between them, such as Tense=Past|VerbForm=Fin, each feature once."
          | _, _, .error item =>
            .fault <| s!"The alternative \"{item}\" must have the form " ++
              "Alt=<head>:<relation>:<live|remote>."
          | some headId, some features, .ok alts =>
            .word { line := number, id := wordId, form, lemma, upos, features, head := headId,
                    deprel, alts }
    | columns =>
      .fault <| s!"The row has {columns.length} column{if columns.length == 1 then "" else "s"}. " ++
        s!"A row has {columnCount} columns with a tab between each two of them, and no spaces " ++
        "in their place."

/-- Parser state between lines. -/
private structure State where
  /-- Completed sentences, most recent first. -/
  done : List RawSentence := []
  /-- Rows of the current sentence, most recent first. -/
  rows : List RawRow := []
  /-- Range lines of the current sentence, most recent first. -/
  ranges : List RawRange := []
  /-- Faults found so far, most recent first. -/
  faults : List ConlluFault := []

/-- Closes the current sentence. A range line whose last id has no row is a fault. A sentence
with no rows is dropped. -/
private def State.close (state : State) : State :=
  let count := state.rows.length
  let open_ := state.ranges.reverse.filter (·.last > count)
  let faults := open_.map fun range =>
    { line := range.line
      message := s!"The range {range.first}-{range.last} ends at the id {range.last}, and the " ++
                 s!"sentence has {count} row{if count == 1 then "" else "s"}." : ConlluFault }
  { done := if count == 0 then state.done
            else { rows := state.rows.reverse, ranges := state.ranges.reverse } :: state.done
    faults := faults.reverse ++ state.faults }

/-- Advances the state by one line. -/
private def State.step (state : State) (number : Nat) (text : String) : State :=
  let next := state.rows.length + 1
  let fault (message : String) : State :=
    { state with faults := { line := number, message } :: state.faults }
  match readLine number text with
  | .blank => state.close
  | .comment => state
  | .fault message => fault message
  | .word row =>
    if row.id == next then { state with rows := row :: state.rows }
    else fault s!"The row has the id {row.id}, and the next id of the sentence is {next}."
  | .range range =>
    if range.first != next then
      fault <| s!"The range {range.first}-{range.last} must start at the next id of the " ++
        s!"sentence, which is {next}."
    else if range.last ≤ range.first then
      fault s!"The range {range.first}-{range.last} must end after its first id."
    else { state with ranges := range :: state.ranges }

/-- Splits a text into lines. A line ends with a line feed, or with a carriage return and a
line feed. -/
private def linesOf (text : String) : List String :=
  (text.splitOn "\n").map fun line =>
    if line.endsWith "\r" then (line.dropEnd 1).toString else line

/-- Parses a CoNLL-U text into sentences. If any line is malformed, returns every fault
instead, in line order. -/
def readConllu (text : String) : Except (List ConlluFault) (List RawSentence) :=
  let start : State := {}
  let final : State :=
    ((linesOf text).zipIdx.foldl (fun state (line, index) => state.step (index + 1) line)
      start).close
  if final.faults.isEmpty then .ok final.done.reverse
  else .error (final.faults.reverse.mergeSort fun first second => first.line ≤ second.line)

/-- Renders features as the FEATS column. -/
private def featuresText (features : Features) : String :=
  if features.isEmpty then "_"
  else "|".intercalate (features.map fun (name, value) => s!"{name}={value}")

/-- Renders alternatives as the MISC column. -/
private def altsText (alts : List RawAlt) : String :=
  if alts.isEmpty then "_"
  else "|".intercalate <| alts.map fun alt =>
    s!"Alt={alt.head}:{alt.relation}:{if alt.live then "live" else "remote"}"

/-- Renders a sentence as lines: one row per word, with each range line just before the row
of its first word. -/
private def sentenceLines (sentence : RawSentence) : List String :=
  sentence.rows.flatMap fun row =>
    ((sentence.ranges.filter (·.first == row.id)).map fun range =>
      s!"{range.first}-{range.last}\t{range.form}\t_\t_\t_\t_\t_\t_\t_\t_") ++
    [s!"{row.id}\t{row.form}\t{row.lemma}\t{row.upos}\t_\t{featuresText row.features}\t" ++
     s!"{row.head}\t{row.deprel}\t_\t{altsText row.alts}"]

/-- Renders sentences as CoNLL-U lines, with an empty line between sentences. The lines hold
only what the parser reads: XPOS and DEPS are `_`, MISC holds only the alternatives, and there
are no comments. -/
def conlluLines (sentences : List RawSentence) : List String :=
  ((sentences.map sentenceLines).intersperse [""]).flatten

/-- Normalises annotation text for storage: every line of `text` ends with a line feed, and
blank lines at the end are dropped. A text of blank lines only yields an empty file. Rows,
comments and the blank lines between sentences are kept. -/
def conlluFile (text : String) : String :=
  let lines := ((linesOf text).reverse.dropWhile (·.trimAscii.isEmpty)).reverse
  String.join (lines.map (· ++ "\n"))

end Baroco.Wire
