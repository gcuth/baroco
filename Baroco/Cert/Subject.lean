import Baroco.Oblig.Gen
import Baroco.Style.Pack
import Baroco.Validity.Check
import Baroco.Syntax.Wf

/-!
# Certificate subject

A certificate is about one version of a document, as the checks read it, and about one
reader's reading. This module holds the data of that subject and the data that the checks
derive from it: the words, the typed rows of the syntax annotations, and the document.
-/

namespace Baroco.Cert

open Baroco.Source

/-- The syntax annotation in force for a paragraph: the paragraph, its reader's name, and
the annotation's sentences as its file holds them. -/
abbrev Annotated : Type := ParaId × String × List Syntax.RawSentence

/-- What a certificate is about: a version of a document as the checks read it, and one
reader's reading. -/
structure Subject where
  /-- The characters of the source. -/
  source : List Char
  /-- The blocks of the source, with their paragraph ids. -/
  parts : List Part
  /-- The lexicon, with all its documents merged into one. -/
  lexicon : Lexicon
  /-- The names of the lexicon's documents, in merge order: `base`, then whichever of
  `triggers`, `house` and `local` exist. -/
  documents : List String
  /-- The owner's style-rule settings, from the lexicon's documents. -/
  settings : Style.Settings
  /-- The syntax annotation in force for each paragraph that has one, in text order. -/
  annotations : List Annotated
  /-- The reading. -/
  reading : Read.Reading
  /-- The runs of proof files that the server holds. A step that needs a proof takes its
  verdict from such a run. -/
  runs : Logic.Runs := fun _ _ => none
  /-- The profiles of the assumed readers, each with a distinct name. -/
  profiles : List State.Profile := []

/-- The typed rows of every annotation, if all of them correctly annotate the words of their
blocks. -/
def typed (blocks : List Block) (annotations : List Annotated) :
    Option (List (ParaId × Parse)) :=
  annotations.mapM fun (para, reader, sentences) => do
    let block ← blocks.find? (·.id == para)
    let rows ← (Syntax.validate block reader sentences).rows
    pure (para, { reader, rows })

namespace Subject

/-- The subject's text blocks. -/
def blocks (subject : Subject) : List Block := textBlocks subject.parts

/-- The typed rows of the subject's annotations. A subject holds only correct annotations,
since an annotation with an error is not in force. -/
def parses (subject : Subject) : List (ParaId × Parse) :=
  (typed subject.blocks subject.annotations).getD []

/-- The subject's document, as every check reads it. -/
def doc (subject : Subject) : Doc := Doc.of subject.blocks subject.lexicon subject.parses

/-- The subject's obligations. -/
def asked (subject : Subject) : Oblig.Asked := Oblig.asked subject.doc

/-- What tier T4 knows of the subject's reading. No other reading is consulted, because
neither the step verdicts nor the author's commitments depend on one. -/
def known (subject : Subject) : Validity.Known :=
  Validity.validityOf subject.doc subject.asked subject.runs subject.reading

/-- What tier T4 knows of every step that the text presents as necessary. -/
def steps (subject : Subject) : List Validity.StepResult := subject.known.steps

/-- What the logic knows of the reading, for the tier T3 checks. -/
def proved (subject : Subject) : State.Proved := subject.known.proved

/-- The subject's document as the style rules read it, with the source's waivers. -/
def styled (subject : Subject) : Doc := Style.waived subject.doc subject.parts

end Subject

end Baroco.Cert
