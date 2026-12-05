import Baroco.Oblig.Gen
import Baroco.Style.Pack
import Baroco.Validity.Check
import Baroco.Syntax.Wf

/-!
# The subject of a certificate

A certificate is about a version of a document as the checks read it, and
about the reading of one reader (the specification, section 16). This module
has the data of this subject, and the data that the checks get from it: the
words, the typed rows of the syntax annotations, and the document.
-/

namespace Baroco.Cert

open Baroco.Source

/-- The syntax annotation in force for a paragraph: the paragraph, the name of its reader
and the sentences of the annotation, as its file has them. -/
abbrev Annotated : Type := ParaId × String × List Syntax.RawSentence

/-- What a certificate is about: a version of a document as the checks read it, and the
reading of one reader. -/
structure Subject where
  /-- The characters of the source. -/
  source : List Char
  /-- The blocks of the source, with their paragraph ids. -/
  parts : List Part
  /-- The lexicon: the documents of the lexicon as one. -/
  lexicon : Lexicon
  /-- The names of the documents of the lexicon, in the order in which they merge: `base`,
  and each of `triggers`, `house` and `local` that there is. -/
  documents : List String
  /-- The settings of the owner for the style rules, from the documents of the lexicon. -/
  settings : Style.Settings
  /-- The syntax annotation in force for each paragraph that has one, in text order. -/
  annotations : List Annotated
  /-- The reading. -/
  reading : Read.Reading
  /-- The runs of proof files that the server has. A step that needs a proof has its verdict
  from such a run. -/
  runs : Logic.Runs := fun _ _ => none
  /-- The profiles of the assumed readers, each with a name of its own. -/
  profiles : List State.Profile := []

/-- The typed rows of each annotation, if each one is a correct annotation of the words of
its block. -/
def typed (blocks : List Block) (annotations : List Annotated) :
    Option (List (ParaId × Parse)) :=
  annotations.mapM fun (para, reader, sentences) => do
    let block ← blocks.find? (·.id == para)
    let rows ← (Syntax.validate block reader sentences).rows
    pure (para, { reader, rows })

/-- The words of each block of text. -/
def wordsOf (blocks : List Block) : List (ParaId × List Word) :=
  blocks.map fun block => (block.id, block.words)

namespace Subject

/-- The blocks of text of the subject. -/
def blocks (subject : Subject) : List Block := textBlocks subject.parts

/-- The typed rows of the annotations of the subject. A subject has correct annotations
only: an annotation with an error is not in force. -/
def parses (subject : Subject) : List (ParaId × Parse) :=
  (typed subject.blocks subject.annotations).getD []

/-- The document of the subject, as each check reads it. -/
def doc (subject : Subject) : Doc := Doc.of subject.blocks subject.lexicon subject.parses

/-- The obligations of the subject. -/
def asked (subject : Subject) : Oblig.Asked := Oblig.asked subject.doc

/-- What tier T4 knows of the reading of the subject. No other reading is read: the
verdicts of the steps and the commitments of the author do not read one. -/
def known (subject : Subject) : Validity.Known :=
  Validity.validityOf subject.doc subject.asked subject.runs subject.reading

/-- What tier T4 knows of each step that the text presents as necessary. -/
def steps (subject : Subject) : List Validity.StepResult := subject.known.steps

/-- What the logic knows of the reading, for the checks of tier T3. -/
def proved (subject : Subject) : State.Proved := subject.known.proved

/-- The document of the subject as the style rules read it: with the waivers in the
source. -/
def styled (subject : Subject) : Doc := Style.waived subject.doc subject.parts

end Subject

end Baroco.Cert
