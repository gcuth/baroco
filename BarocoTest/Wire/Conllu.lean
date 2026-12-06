import Baroco.Wire.Conllu

/-!
# Tests for `Baroco.Wire.Conllu`
-/

namespace BarocoTest.Wire.Conllu

open Baroco.Wire
open Baroco.Syntax

deriving instance DecidableEq for Except

/-- A row of a file: ten columns with tabs between them. -/
def row (columns : List String) : String := "\t".intercalate columns

/-- A row of a word with the id `id`, the form `form`, the head `head` and the relation
`relation`. The lemma is the form, and the other columns are plain. -/
def word (id form : String) (head relation : String) (misc : String := "_") : String :=
  row [id, form, form, "NOUN", "_", "_", head, relation, "_", misc]

/-- The first sentence of the worked example, "Every event has a cause.", as CoNLL-U. -/
def example1 : String :=
  "# text = Every event has a cause.\n" ++
  "1\tEvery\tevery\tDET\t_\t_\t2\tdet\t_\t_\n" ++
  "2\tevent\tevent\tNOUN\t_\tNumber=Sing\t3\tnsubj\t_\t_\n" ++
  "3\thas\thave\tVERB\t_\tMood=Ind|Tense=Pres|VerbForm=Fin\t0\troot\t_\t_\n" ++
  "4\ta\ta\tDET\t_\t_\t5\tdet\t_\t_\n" ++
  "5\tcause\tcause\tNOUN\t_\tNumber=Sing\t3\tobj\t_\t_\n" ++
  "6\t.\t.\tPUNCT\t_\t_\t3\tpunct\t_\t_\n"

/-- The faults of a text: the line and the message of each. -/
def faults (text : String) : List (Nat × String) :=
  match readConllu text with
  | .ok _ => []
  | .error found => found.map fun fault => (fault.line, fault.message)

/-- The sentences of a text: for each, the ids and the forms of its rows. -/
def forms (text : String) : Option (List (List (Nat × String))) :=
  (readConllu text).toOption.map fun sentences =>
    sentences.map fun sentence => sentence.rows.map fun row => (row.id, row.form)

/-! ## Rows -/

#guard forms example1 =
  some [[(1, "Every"), (2, "event"), (3, "has"), (4, "a"), (5, "cause"), (6, ".")]]
-- A row has its line, its lemma, its tag, its features, its head and its relation as text.
/-- The third row of that sentence: the word "has". -/
def third : Option RawRow :=
  (readConllu example1).toOption.bind fun sentences =>
    sentences.head?.bind fun sentence => sentence.rows[2]?

#guard third.map (fun row => (row.line, row.lemma, row.upos)) = some (4, "have", "VERB")
#guard third.map (fun row => (row.head, row.deprel)) = some (0, "root")
#guard third.map (·.features) = some [("Mood", "Ind"), ("Tense", "Pres"), ("VerbForm", "Fin")]

/-! ## Sentences, comments and line ends -/

-- A blank line ends a sentence, and the ids start again at 1.
#guard forms (word "1" "One" "0" "root" ++ "\n\n" ++ word "1" "Two" "0" "root" ++ "\n") =
  some [[(1, "One")], [(1, "Two")]]
-- More blank lines, a comment between sentences, no line end at the end, and the line ends
-- of another system change nothing.
#guard forms ("\n\n# a\n" ++ word "1" "One" "0" "root" ++ "\n\n\n# b\n" ++ word "1" "Two" "0" "root") =
  some [[(1, "One")], [(1, "Two")]]
#guard forms (word "1" "One" "0" "root" ++ "\r\n\r\n" ++ word "1" "Two" "0" "root" ++ "\r\n") =
  some [[(1, "One")], [(1, "Two")]]
-- A comment inside a sentence does not end it.
#guard forms (word "1" "One" "2" "det" ++ "\n# c\n" ++ word "2" "two" "0" "root") =
  some [[(1, "One"), (2, "two")]]
-- A text with no row has no sentence.
#guard forms "" = some [] && forms "# only a comment\n\n" = some []
-- The line of a row counts each line of the text, from 1.
#guard ((readConllu ("# a\n\n" ++ word "1" "One" "0" "root")).toOption.map fun sentences =>
    sentences.flatMap fun sentence => sentence.rows.map (·.line)) = some [3]

/-! ## Range lines: a token of two words -/

/-- A sentence with the contraction `doesn't`. -/
def contraction : String :=
  word "1" "It" "3" "nsubj" ++ "\n" ++
  row ["2-3", "doesn't", "_", "_", "_", "_", "_", "_", "_", "_"] ++ "\n" ++
  word "2" "does" "4" "aux" ++ "\n" ++ word "3" "n't" "4" "advmod" ++ "\n" ++
  word "4" "follow" "0" "root" ++ "\n"

#guard forms contraction = some [[(1, "It"), (2, "does"), (3, "n't"), (4, "follow")]]
#guard ((readConllu contraction).toOption.map fun sentences =>
    sentences.flatMap fun sentence => sentence.ranges.map fun range =>
      (range.line, range.first, range.last, range.form)) = some [(2, 2, 3, "doesn't")]

/-! ## Alternatives in the column MISC -/

/-- The alternatives of the first row of a text with one row whose column MISC is `misc`. -/
def alts (misc : String) : Option (List (Nat × String × Bool)) :=
  (readConllu (word "1" "One" "0" "root" misc)).toOption.bind fun sentences =>
    (sentences.head?.bind (·.rows.head?)).map fun row =>
      row.alts.map fun alt => (alt.head, alt.relation, alt.live)

#guard alts "_" = some []
#guard alts "Alt=3:obl:live" = some [(3, "obl", true)]
#guard alts "Alt=5:nmod:remote" = some [(5, "nmod", false)]
-- A relation can have a subtype, and a row can have more than one alternative.
#guard alts "Alt=3:nmod:poss:live|Alt=0:root:remote" =
  some [(3, "nmod:poss", true), (0, "root", false)]
-- Another item of the column is not read.
#guard alts "SpaceAfter=No|Alt=3:obl:live|Note" = some [(3, "obl", true)]
#guard faults (word "1" "One" "0" "root" "Alt=3:obl") =
  [(1, "The alternative \"Alt=3:obl\" must have the form Alt=<head>:<relation>:<live|remote>.")]
#guard (faults (word "1" "One" "0" "root" "Alt=x:obl:live")).length = 1
#guard (faults (word "1" "One" "0" "root" "Alt=3:obl:maybe")).length = 1
#guard (faults (word "1" "One" "0" "root" "Alt=3::live")).length = 1
#guard (faults (word "1" "One" "0" "root" "Alt=")).length = 1

/-! ## Faults name the line -/

-- A row has ten columns with tabs between them.
#guard faults "1 One one NOUN _ _ 0 root _ _" =
  [(1, "The row has 1 column. A row has 10 columns with a tab between each two of them, " ++
       "and no spaces in their place.")]
#guard faults ("# a\n" ++ row ["1", "One", "one", "NOUN", "_", "_", "0", "root", "_"]) =
  [(2, "The row has 9 columns. A row has 10 columns with a tab between each two of them, " ++
       "and no spaces in their place.")]
-- The id of a row is the next number of its sentence.
#guard faults (word "1" "One" "0" "root" ++ "\n" ++ word "3" "two" "1" "dep") =
  [(2, "The row has the id 3, and the next id of the sentence is 2.")]
#guard faults (word "2" "One" "0" "root") =
  [(1, "The row has the id 2, and the next id of the sentence is 1.")]
#guard faults (word "x" "One" "0" "root") =
  [(1, "The id \"x\" must be a number such as 3, or a range such as 3-4 for a token of two " ++
       "words.")]
#guard faults (word "0" "One" "0" "root") =
  [(1, "The row has the id 0, and the next id of the sentence is 1.")]
-- An annotation has no empty node.
#guard faults (word "1" "One" "0" "root" ++ "\n" ++ word "1.1" "two" "1" "dep") =
  [(2, "The id \"1.1\" is the id of an empty node. An annotation has no empty nodes.")]
-- The head is a number, and the form and the lemma have a character.
#guard faults (word "1" "One" "_" "root") =
  [(1, "The head \"_\" must be the id of a row of the sentence, or 0 for the root.")]
#guard faults (row ["1", "", "one", "NOUN", "_", "_", "0", "root", "_", "_"]) =
  [(1, "The column FORM is empty.")]
#guard faults (row ["1", "One", "", "NOUN", "_", "_", "0", "root", "_", "_"]) =
  [(1, "The column LEMMA is empty.")]
-- The column FEATS has the form of features.
#guard faults (row ["1", "One", "one", "NOUN", "_", "Number", "0", "root", "_", "_"]) =
  [(1, "The column FEATS \"Number\" must be \"_\" or features with \"|\" between them, such " ++
       "as Tense=Past|VerbForm=Fin, each feature once.")]
#guard (faults (row ["1", "One", "one", "NOUN", "_", "", "0", "root", "_", "_"])).length = 1
-- A range starts at the next id, has two ids or more, and each of its ids has a row.
#guard faults (row ["2-3", "ab", "_", "_", "_", "_", "_", "_", "_", "_"] ++ "\n" ++
    word "1" "a" "0" "root") =
  [(1, "The range 2-3 must start at the next id of the sentence, which is 1.")]
#guard faults (row ["1-1", "a", "_", "_", "_", "_", "_", "_", "_", "_"] ++ "\n" ++
    word "1" "a" "0" "root") =
  [(1, "The range 1-1 must end after its first id.")]
#guard faults (row ["1-2", "ab", "_", "_", "_", "_", "_", "_", "_", "_"] ++ "\n" ++
    word "1" "a" "0" "root") =
  [(1, "The range 1-2 ends at the id 2, and the sentence has 1 row.")]
-- Each line with a fault is in the list, in the order of the lines.
#guard (faults ("1 a\n" ++ word "1" "One" "x" "root" ++ "\n\n" ++ word "5" "Two" "0" "root")).map
    (·.1) = [1, 2, 4]

/-! ## The text of an annotation for a file -/

-- Each line ends with a line feed, and the text has no blank line at its end.
#guard conlluFile "a\tb\nc" = "a\tb\nc\n"
#guard conlluFile "a\r\nb\r\n" = "a\nb\n"
#guard conlluFile "# a comment\na\n\nb\n\n \n\n" = "# a comment\na\n\nb\n"
-- A blank line at the start or between two sentences stays.
#guard conlluFile "\na\n\n\nb" = "\na\n\n\nb\n"
-- An annotation with no row is an empty file.
#guard conlluFile "" = "" && conlluFile "\n \n" = ""
-- The text of a file is its own text for a file.
#guard conlluFile (conlluFile "a\r\n\r\nb\n\n") = conlluFile "a\r\n\r\nb\n\n"

/-! ## The rows of an annotation as text -/

/-- The lines of the rows of a text. -/
def rowLines (text : String) : Option (List String) :=
  (readConllu text).toOption.map conlluLines

-- The lines have the columns that the checks read, and `_` in each other column. A comment
-- is no row, so it is not in the lines.
#guard rowLines example1 = some ((example1.splitOn "\n").drop 1 |>.dropLast)
#guard rowLines ("# a note of the reader\n" ++
    row ["1", "One", "one", "NUM", "CD", "NumType=Card", "0", "root", "0:root", "Note=x"]) =
  some [row ["1", "One", "one", "NUM", "_", "NumType=Card", "0", "root", "_", "_"]]
-- One blank line is between two sentences.
#guard rowLines ("\n\n# a\n" ++ word "1" "One" "0" "root" ++ "\n\n\n# b\n" ++
    word "1" "Two" "0" "root") =
  some [word "1" "One" "0" "root", "", word "1" "Two" "0" "root"]
-- A range line is before the row of its first word.
#guard rowLines contraction = some ((contraction.splitOn "\n").dropLast)
-- The alternatives are in the column MISC. Another item of the column is not in the lines.
#guard rowLines (word "1" "One" "0" "root" "SpaceAfter=No|Alt=3:nmod:poss:live|Alt=0:root:remote") =
  some [word "1" "One" "0" "root" "Alt=3:nmod:poss:live|Alt=0:root:remote"]
#guard rowLines "" = some []

/-- The rows and the range lines of some sentences, without the numbers of their lines. -/
def content (sentences : List RawSentence) :
    List (List (Nat × String × String × String × Features × Nat × String × List RawAlt) ×
      List (Nat × Nat × String)) :=
  sentences.map fun sentence =>
    (sentence.rows.map fun row =>
       (row.id, row.form, row.lemma, row.upos, row.features, row.head, row.deprel, row.alts),
     sentence.ranges.map fun range => (range.first, range.last, range.form))

-- The lines are a text with the same rows.
#guard [example1, contraction, word "1" "One" "0" "root" "Alt=3:obl:live" ++ "\n\n" ++
    word "1" "Two" "0" "root"].all fun text =>
  match readConllu text with
  | .ok sentences =>
    (readConllu ("\n".intercalate (conlluLines sentences))).toOption.map content ==
      some (content sentences)
  | .error _ => false

end BarocoTest.Wire.Conllu
