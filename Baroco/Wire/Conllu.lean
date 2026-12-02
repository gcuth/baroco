/-!
# CoNLL-U text

A syntax annotation comes as CoNLL-U text, with one file for each paragraph. A
row is one word: ten columns with tabs between them. A blank line ends a
sentence, and the ids of the words start again at 1 in each sentence. A line
that starts with `#` is a comment. A range line, such as `2-3`, gives the form
of a token that is two words, such as `doesn't`.

This module reads the text into raw rows: the columns as text, with the
numbers of the columns ID and HEAD. It does not know the words of the
paragraph or the lists of Universal Dependencies; the checks of the syntax
layer compare the rows with them. A fault of the form names its line, and the
reader gives each line with a fault.

A reader of a text can give a second analysis for a word in the column MISC:
`Alt=<head>:<relation>:<live|remote>`.
-/

namespace Baroco.Wire

/-- A second analysis of a word: another head and another relation. -/
structure RawAlt where
  /-- The id of the head in the sentence, or 0 for the root. -/
  head : Nat
  /-- The label of the relation. -/
  relation : String
  /-- Is the analysis live: could a careful reader take it? If not, it is remote. -/
  live : Bool
  deriving DecidableEq, Repr

/-- A row of a file: one word of a sentence, with its columns as text. -/
structure RawRow where
  /-- The number of the line in the text. The first line has the number 1. -/
  line : Nat
  /-- The id of the word in its sentence. The first word has the id 1. -/
  id : Nat
  /-- The column FORM. -/
  form : String
  /-- The column LEMMA. -/
  lemma : String
  /-- The column UPOS. -/
  upos : String
  /-- The column FEATS. -/
  feats : String
  /-- The column HEAD: the id of the head in the sentence, or 0 for the root. -/
  head : Nat
  /-- The column DEPREL. -/
  deprel : String
  /-- The alternatives of the column MISC. -/
  alts : List RawAlt
  deriving DecidableEq, Repr

/-- A range line: a token that is the words with the ids `first` to `last`. -/
structure RawRange where
  /-- The number of the line in the text. -/
  line : Nat
  /-- The id of the first word. -/
  first : Nat
  /-- The id of the last word. -/
  last : Nat
  /-- The form of the token. -/
  form : String
  deriving DecidableEq, Repr

/-- A sentence of a file. -/
structure RawSentence where
  /-- The rows, in order: the ids are 1, 2, and so on. -/
  rows : List RawRow
  /-- The range lines. -/
  ranges : List RawRange
  deriving DecidableEq, Repr

/-- A fault of the form of a CoNLL-U text. -/
structure ConlluFault where
  /-- The number of the line. -/
  line : Nat
  /-- What is wrong, and how to correct it. -/
  message : String
  deriving DecidableEq, Repr

/-- The number of columns of a row. -/
def columnCount : Nat := 10

/-- Read one alternative: the text after `Alt=`. The head is before the first colon, and
`live` or `remote` is after the last colon. -/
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

/-- The alternatives in the column MISC, or the first item that starts with `Alt=` and has
not the form of an alternative. An item of another kind is not read. -/
private def readAlts (misc : String) : Except String (List RawAlt) :=
  ((misc.splitOn "|").filter (·.startsWith "Alt=")).mapM fun item =>
    match readAlt (item.drop 4).toString with
    | some alt => pure alt
    | none => throw item

/-- What the column ID of a line says. -/
private inductive Id where
  /-- The id of a word. -/
  | word (id : Nat)
  /-- The ids of a token of two words or more. -/
  | range (first last : Nat)
  /-- The id of an empty node, which an annotation does not have. -/
  | emptyNode
  /-- No id. -/
  | none

/-- Read the column ID. -/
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

/-- What a line of a text is. -/
private inductive Line where
  /-- A blank line: the end of a sentence. -/
  | blank
  /-- A comment. -/
  | comment
  /-- The row of the word with the id `row.id`. -/
  | word (row : RawRow)
  /-- A range line. -/
  | range (range : RawRange)
  /-- A line with a fault. -/
  | fault (message : String)

/-- Read one line. `number` is the number of the line. -/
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
        else match head.toNat?, readAlts misc with
          | none, _ =>
            .fault <| s!"The head \"{head}\" must be the id of a row of the sentence, or 0 for " ++
              "the root."
          | _, .error item =>
            .fault <| s!"The alternative \"{item}\" must have the form " ++
              "Alt=<head>:<relation>:<live|remote>."
          | some headId, .ok alts =>
            .word { line := number, id := wordId, form, lemma, upos, feats, head := headId,
                    deprel, alts }
    | columns =>
      .fault <| s!"The row has {columns.length} column{if columns.length == 1 then "" else "s"}. " ++
        s!"A row has {columnCount} columns with a tab between each two of them, and no spaces " ++
        "in their place."

/-- The state of the reader between two lines. -/
private structure State where
  /-- The sentences that are complete, last sentence first. -/
  done : List RawSentence := []
  /-- The rows of the current sentence, last row first. -/
  rows : List RawRow := []
  /-- The range lines of the current sentence, last line first. -/
  ranges : List RawRange := []
  /-- The faults, last fault first. -/
  faults : List ConlluFault := []

/-- The state after the end of a sentence. A range line whose last id has no row is a fault.
A sentence with no row is no sentence. -/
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

/-- The state after one more line. -/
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

/-- Read a CoNLL-U text into its sentences. If the text has a fault of the form, the result
is each line with a fault, in the order of the lines. -/
def readConllu (text : String) : Except (List ConlluFault) (List RawSentence) :=
  let lines := (text.splitOn "\n").map fun line =>
    if line.endsWith "\r" then (line.dropEnd 1).toString else line
  let start : State := {}
  let final : State :=
    (lines.zipIdx.foldl (fun state (line, index) => state.step (index + 1) line) start).close
  if final.faults.isEmpty then .ok final.done.reverse
  else .error (final.faults.reverse.mergeSort fun first second => first.line ≤ second.line)

end Baroco.Wire
