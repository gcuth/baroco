import Baroco.Cert.Subject
import Baroco.Style.Pack
import Baroco.Wire.Blocks
import Baroco.Wire.Conllu
import Baroco.Wire.Lexicon
import Baroco.Wire.Profile
import Baroco.Wire.Reading
import Baroco.Wire.Words

/-!
# Ties between a certificate file and the workspace

A literal in a certificate file restates workspace data. A `#guard` line ties the literal to
its file: it reads the file's text (`include_str`) with the wire-format parser and compares
the result with the literal. Every function in this module is the test behind one such line.

A test is false for a text that the parser rejects. Lean's evaluator runs the tests; they are
not theorems, and the certificate says so.
-/

namespace Baroco.Cert

open Lean (Json)
open Baroco.Source
open Baroco.Wire

/-- Parses a JSON text with a wire-format decoder, if the text is JSON and the decoder
accepts it. -/
def parsed {α : Type} (decode : Cursor → Decoded α) (text : String) : Option α :=
  match Json.parse text with
  | .ok json => (decode (Cursor.top json)).toOption
  | .error _ => none

/-- Whether the literal `source` is the text of the source file. -/
def isSource (text : String) (source : List Char) : Bool := text.toList == source

/-- Whether the literal `parts` is the blocks record of the source `source`. -/
def areBlocks (record : String) (source : List Char) (parts : List Part) : Bool :=
  (parsed (decodeBlocks source) record).any (·.1 == parts)

/-- Whether each text in `records` is the words record of one text block of the literal
`parts`, in block order. A block's words record is a function of the block, so the words
files add nothing to the blocks; a file that differs from this record is a fault in the
workspace. -/
def areWords (records : List String) (parts : List Part) : Bool :=
  let blocks := textBlocks parts
  records.length == blocks.length &&
  (records.zip blocks).all fun (record, block) =>
    (parsed pure record).any (·.value == encodeWords block)

/-- Whether the literal `lexicon` is the documents `documents`, merged in order. -/
def isLexicon (documents : List String) (lexicon : Lexicon) : Bool :=
  (documents.mapM (parsed Cursor.lexiconDocument)).any (mergedLexicon · == lexicon)

/-- Whether the literal `settings` holds the owner's style-rule settings from the documents
`documents`, merged in order. -/
def areSettings (documents : List String) (settings : Style.Settings) : Bool :=
  (documents.mapM (parsed (documentSettings (Style.rules.map (·.id))))).any
    (mergedSettings · == settings)

/-- Whether the literal `profile` is the profile in the document `document`. -/
def isProfile (document : String) (profile : State.Profile) : Bool :=
  (parsed Cursor.profile document).any (· == profile)

/-- Whether each text in `files` is the CoNLL-U text of one annotation in the literal
`annotations`, in the literal's order. -/
def areAnnotations (files : List String) (annotations : List Annotated) : Bool :=
  files.length == annotations.length &&
  (files.zip annotations).all fun (file, _, _, sentences) =>
    match readConllu file with
    | .ok found => found == sentences
    | .error _ => false

/-- Whether the literal `reading` is the current part of the stored reading `record`, for the
blocks `parts`. -/
def isReading (record : String) (parts : List Part) (reading : Read.Reading) : Bool :=
  (parsed Cursor.stored record).any fun stored =>
    (stored.current (stampOf (textBlocks parts))).1 == reading

end Baroco.Cert
