import Baroco.Style.Rule

/-!
# The lexical detector

Lexical rules share one detector. The detector takes the name of a class of
the lexicon, so a new banned word or phrase is a change of data.

A member of a class matches a word by the key of its form. In a paragraph
with a syntax annotation in force, a member also matches a word by the key of
the lemma of its row, and a member with a part of speech, such as
`leverage/VERB`, matches a word with this lemma and this part of speech. The
rule does not give such a hit without the annotation, so its finding names the
reader.
-/

namespace Baroco.Style

open Baroco.Source

/-- Do the words start with the forms with the numbers `forms`? Each word is compared by the
number of its key. -/
def startsWith (forms : List Nat) (words : List Word) : Bool :=
  match forms, words with
  | [], _ => true
  | _ :: _, [] => false
  | form :: more, word :: rest => word.code == form && startsWith more rest

/-- Is the lemma of a row a member of the class `name`, or are the lemma and the part of
speech of the row a member with a part of speech? -/
def lemmaInClass (lexicon : Lexicon) (name : String) (row : Syntax.Row) : Bool :=
  (lexicon.members name).contains (formKey row.lemma) ||
  (lexicon.tagged name).contains (formKey row.lemma, row.upos.name)

/-- Is the word of a row a member of the class `name`: by its form, by its lemma, or by its
lemma and its part of speech? -/
def rowInClass (lexicon : Lexicon) (name : String) (row : Syntax.Row) : Bool :=
  lexicon.has name row.form || lemmaInClass lexicon name row

/-- A class of the lexicon for a check that reads each word of a text: the numbers of its
members, which the check computes one time (`Lexicon.formCodes`). -/
private structure Scan where
  /-- The lexicon. -/
  lexicon : Lexicon
  /-- The name of the class. -/
  name : String
  /-- The numbers of the members that are single forms. -/
  forms : List Nat
  /-- The numbers of the forms of each multiword member. -/
  phrases : List (List Nat)
  /-- The numbers of the declared terms, for a check that leaves them out. A check that
  reads them has none. -/
  terms : Option (List Nat)

/-- The class `name` of a lexicon for a check that reads each word. With `exemptTechnical`,
the check leaves out the declared terms. -/
private def Scan.of (lexicon : Lexicon) (name : String) (exemptTechnical : Bool) : Scan :=
  { lexicon, name
    forms := lexicon.formCodes name
    phrases := lexicon.phraseCodes name
    terms := if exemptTechnical then some lexicon.termCodes else none }

/-- The hits of a class from the first of `words` on, in the paragraph `para`. A word gives a
hit if it is a member of the class: its form is a member, or the row of the word in a syntax
annotation is a member by its lemma (`lemmaInClass`). A run of words gives a hit for each
multiword member that starts at its first word. A check that leaves out the declared terms
gives no hit for a word if its form, or the lemma of its row, has the register
`technical`. -/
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

/-- The hits of the class `name` of the lexicon: each word of the document that is a member
of the class, and each run of words that is a multiword member. -/
def lexical (name : String) (doc : Doc) : List Hit :=
  let scan := Scan.of doc.lexicon name false
  doc.paras.flatMap fun para => lexicalFrom scan para para.words

/-- The hits of the class `name`, without the words that the lexicon registers as
`technical`: the owner or a reader decided that such a word is a term of the field in this
workspace. -/
def lexicalNonTechnical (name : String) (doc : Doc) : List Hit :=
  let scan := Scan.of doc.lexicon name true
  doc.paras.flatMap fun para => lexicalFrom scan para para.words

/-- The reason of a hit of the class `name` at a claim that nothing in the text supports. -/
def unsupportedReason (name : String) : String :=
  s!"class {name}, and nothing in the text supports the claim"

/-- The hits of the class `name` of the lexicon (`lexical`), for a class of words that mark a
claim as sure.

In the view of a reader, a hit is a ban with a reason of its own if the reader finds nothing
in the text that supports the marked claim: the answer of the reading to the obligation of
the kind `STANCE` at the first word of the hit names no unit. -/
def unsupported (name : String) (doc : Doc) : List Hit :=
  (lexical name doc).map fun hit =>
    match doc.answerTo ⟨hit.para, .stance, hit.span.start⟩ with
    | some (.support []) => { hit with severity := some .ban, why := unsupportedReason name }
    | _ => hit

/--
The hits of the characters of the class `name`: each word whose form is a member
of the class, and each word that has a character of the class. A member of one
character is a character of the class.

Thus the right single quotation mark gives a hit where it stands alone, and
also inside a word such as `doesn’t`.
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
