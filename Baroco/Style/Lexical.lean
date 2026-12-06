import Baroco.Style.Rule

/-!
# Lexical detector

All lexical rules share one detector, which takes the name of a lexicon class, so a new
banned word or phrase is a change of data, not of code.

A class member matches a word by the key of its form. In a paragraph with a syntax
annotation in force, a member also matches a word by the key of the lemma in its row, and a
member with a part of speech, such as `leverage/VERB`, matches a word with that lemma and
part of speech. Without the annotation the rule would not report such a hit, so its finding
names the reader.
-/

namespace Baroco.Style

open Baroco.Source

/-- Whether the words start with the forms whose codes are `forms`. Each word is compared by
the code of its key. -/
def startsWith (forms : List Nat) (words : List Word) : Bool :=
  match forms, words with
  | [], _ => true
  | _ :: _, [] => false
  | form :: more, word :: rest => word.code == form && startsWith more rest

/-- Whether the lemma of a row is a member of the class `name`, or the lemma and part of
speech of the row together match a member with a part of speech. -/
def lemmaInClass (lexicon : Lexicon) (name : String) (row : Syntax.Row) : Bool :=
  (lexicon.members name).contains (formKey row.lemma) ||
  (lexicon.tagged name).contains (formKey row.lemma, row.upos.name)

/-- Whether the word of a row is a member of the class `name`, by its form, its lemma, or its
lemma and part of speech. -/
def rowInClass (lexicon : Lexicon) (name : String) (row : Syntax.Row) : Bool :=
  lexicon.has name row.form || lemmaInClass lexicon name row

/-- A lexicon class prepared for a check that reads every word of a text: the codes of its
members, computed once (`Lexicon.formCodes`). -/
private structure Scan where
  /-- The lexicon. -/
  lexicon : Lexicon
  /-- The name of the class. -/
  name : String
  /-- Codes of the members that are single forms. -/
  forms : List Nat
  /-- Codes of the forms of each multiword member. -/
  phrases : List (List Nat)
  /-- Codes of the declared terms, for a check that skips them; `none` for a check that reads
  them. -/
  terms : Option (List Nat)

/-- Prepares the class `name` for a check that reads every word. With `exemptTechnical`, the
check skips the declared terms. -/
private def Scan.of (lexicon : Lexicon) (name : String) (exemptTechnical : Bool) : Scan :=
  { lexicon, name
    forms := lexicon.formCodes name
    phrases := lexicon.phraseCodes name
    terms := if exemptTechnical then some lexicon.termCodes else none }

/-- Hits for a class in the paragraph `para`, from the first of the words onwards. A word is a
hit if it is a member of the class: its form is a member, or its row in a syntax annotation
is a member by its lemma (`lemmaInClass`). Every multiword member that starts at a word is a
hit too. A check that skips the declared terms reports no hit for a single word whose form,
or the lemma of whose row, has the register `technical`. -/
private def lexicalFrom (scan : Scan) (para : Para) : List Word → List Hit
  | [] => []
  | word :: rest =>
    let why := s!"class {scan.name}"
    let row := para.rowOf word.index
    let isMember := scan.forms.contains word.code ||
      row.any (lemmaInClass scan.lexicon scan.name)
    let isTerm := scan.terms.any fun terms =>
      terms.contains word.code || row.any fun found => scan.lexicon.isTerm found.lemma
    let single : List Hit :=
      if isMember && !isTerm then
        [{ para := para.block.id, span := ⟨word.index, word.index + 1⟩, why }]
      else []
    let multiword : List Hit := scan.phrases.filterMap fun forms =>
      if startsWith forms (word :: rest) then
        some { para := para.block.id, span := ⟨word.index, word.index + forms.length⟩, why }
      else none
    single ++ multiword ++ lexicalFrom scan para rest

/-- Hits for the lexicon class `name`: every word of the document that is a member of the
class, and every run of words that is a multiword member. -/
def lexical (name : String) (doc : Doc) : List Hit :=
  let scan := Scan.of doc.lexicon name false
  doc.paras.flatMap fun para => lexicalFrom scan para para.words

/-- Hits for the class `name`, without the words that the lexicon registers as `technical`:
words that the owner or a reader has decided are terms of the field in this workspace. -/
def lexicalNonTechnical (name : String) (doc : Doc) : List Hit :=
  let scan := Scan.of doc.lexicon name true
  doc.paras.flatMap fun para => lexicalFrom scan para para.words

/-- Reason for a hit of the class `name` on a claim that nothing in the text supports. -/
def unsupportedReason (name : String) : String :=
  s!"class {name}, and nothing in the text supports the claim"

/-- Hits for the lexicon class `name` (`lexical`), for a class of words that mark a claim as
certain.

In a reader's view, a hit becomes a ban with a reason of its own if the reader finds nothing
in the text that supports the marked claim: the reading's answer to the `STANCE` obligation at
the first word of the hit names no unit. -/
def unsupported (name : String) (doc : Doc) : List Hit :=
  (lexical name doc).map fun hit =>
    match doc.answerTo ⟨hit.para, .stance, hit.span.start⟩ with
    | some (.support []) => { hit with severity := some .ban, why := unsupportedReason name }
    | _ => hit

/--
Hits for the characters of the class `name`: every word whose form is a member of the class,
and every word that contains one of its characters. The characters of the class are its
one-character members.

So the right single quotation mark is a hit both where it stands alone and inside a word
such as `doesn’t`.
-/
def characters (name : String) (doc : Doc) : List Hit :=
  let marks : List Char := (doc.lexicon.members name).filterMap fun member =>
    match member.toList with
    | [mark] => some mark
    | _ => none
  let forms := doc.lexicon.formCodes name
  doc.paras.flatMap fun para =>
    para.words.filterMap fun word =>
      if forms.contains word.code || word.chars.any marks.contains then
        some { para := para.block.id, span := ⟨word.index, word.index + 1⟩
               why := s!"class {name}" }
      else none

end Baroco.Style
