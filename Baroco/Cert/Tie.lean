import Baroco.Cert.Subject
import Baroco.Style.Pack
import Baroco.Wire.Blocks
import Baroco.Wire.Conllu
import Baroco.Wire.Lexicon
import Baroco.Wire.Profile
import Baroco.Wire.Reading
import Baroco.Wire.Words

/-!
# The ties of a certificate file to the workspace

A literal of a certificate file restates data of the workspace. A `#guard`
line of the file ties the literal to its file: it reads the text of the file
(`include_str`) with the parser of the wire format, and compares the result
with the literal (the specification, section 16). Each function of this
module is the test of one such line.

A test is false for a text that the parser does not accept. The evaluator of
Lean runs the tests: they are no theorems, and the certificate says so.
-/

namespace Baroco.Cert

open Lean (Json)
open Baroco.Source
open Baroco.Wire

/-- The value that a parser of the wire format reads from a JSON text, if the text is JSON
and the parser accepts it. -/
def parsed {α : Type} (decode : Cursor → Decoded α) (text : String) : Option α :=
  match Json.parse text with
  | .ok json => (decode (Cursor.top json)).toOption
  | .error _ => none

/-- Is the literal `source` the text of the source file? -/
def isSource (text : String) (source : List Char) : Bool := text.toList == source

/-- Is the literal `parts` the record of the blocks of the source `source`? -/
def areBlocks (record : String) (source : List Char) (parts : List Part) : Bool :=
  (parsed (decodeBlocks source) record).any (·.1 == parts)

/-- Is each text of `records` the record of the words of one block of text of the literal
`parts`, in the order of the blocks? The record of a block is a function of the block, so
the files of the words say nothing more than the blocks: a file that is not this record is
a fault of the workspace. -/
def areWords (records : List String) (parts : List Part) : Bool :=
  let blocks := textBlocks parts
  records.length == blocks.length &&
  (records.zip blocks).all fun (record, block) =>
    (parsed pure record).any (·.value == encodeWords block)

/-- Is the literal `lexicon` the documents `documents`, merged in their order? -/
def isLexicon (documents : List String) (lexicon : Lexicon) : Bool :=
  (documents.mapM (parsed Cursor.lexiconDocument)).any (mergedLexicon · == lexicon)

/-- Is the literal `settings` the settings of the owner for the style rules in the documents
`documents`, merged in their order? -/
def areSettings (documents : List String) (settings : Style.Settings) : Bool :=
  (documents.mapM (parsed (documentSettings (Style.rules.map (·.id))))).any
    (mergedSettings · == settings)

/-- Is the literal `profile` the profile of the document `document`? -/
def isProfile (document : String) (profile : State.Profile) : Bool :=
  (parsed Cursor.profile document).any (· == profile)

/-- Is each text of `files` the CoNLL-U text of one annotation of the literal `annotations`,
in the order of the literal? -/
def areAnnotations (files : List String) (annotations : List Annotated) : Bool :=
  files.length == annotations.length &&
  (files.zip annotations).all fun (file, _, _, sentences) =>
    match readConllu file with
    | .ok found => found == sentences
    | .error _ => false

/-- Is the literal `reading` the current part of the stored reading `record`, for the blocks
`parts`? -/
def isReading (record : String) (parts : List Part) (reading : Read.Reading) : Bool :=
  (parsed Cursor.stored record).any fun stored =>
    (stored.current (stampOf (textBlocks parts))).1 == reading

end Baroco.Cert
