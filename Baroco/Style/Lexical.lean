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

/-- Do the words start with the forms `forms`? Each word is compared by its key. -/
def startsWith (forms : List String) (words : List Word) : Bool :=
  match forms, words with
  | [], _ => true
  | _ :: _, [] => false
  | form :: more, word :: rest => word.key == form && startsWith more rest

/-- Is the lemma of a row a member of the class `name`, or are the lemma and the part of
speech of the row a member with a part of speech? -/
def lemmaInClass (lexicon : Lexicon) (name : String) (row : Syntax.Row) : Bool :=
  (lexicon.members name).contains (formKey row.lemma) ||
  (lexicon.tagged name).contains (formKey row.lemma, row.upos.name)

/-- Is the word of a row a member of the class `name`: by its form, by its lemma, or by its
lemma and its part of speech? -/
def rowInClass (lexicon : Lexicon) (name : String) (row : Syntax.Row) : Bool :=
  lexicon.has name row.form || lemmaInClass lexicon name row

/-- Is the word a member of the class `name`? The form of the word is a member, or the row
`row` of the word in a syntax annotation is a member by its lemma (`lemmaInClass`). -/
private def isMember (lexicon : Lexicon) (name : String) (word : Word)
    (row : Option Syntax.Row) : Bool :=
  lexicon.has name word.form || row.any (lemmaInClass lexicon name)

/-- The hits of a class from the first of `words` on, in the paragraph `para`. A word gives a
hit if it is a member of the class (`isMember`), and for each multiword member that starts
at the word. With `exemptTechnical`, a word gives no hit if its form, or the lemma of its
row, has the register `technical`. -/
private def lexicalFrom (lexicon : Lexicon) (name : String) (exemptTechnical : Bool)
    (para : Para) : List Word → List Hit
  | [] => []
  | word :: rest =>
    let why := s!"class {name}"
    let row := para.rowOf word.index
    let isTerm := lexicon.isTerm word.form || row.any fun found => lexicon.isTerm found.lemma
    let single : List Hit :=
      if isMember lexicon name word row && !(exemptTechnical && isTerm) then
        [{ para := para.block.id, span := ⟨word.index, word.index + 1⟩, why }]
      else []
    let multiword : List Hit := (lexicon.phrases name).filterMap fun forms =>
      if startsWith forms (word :: rest) then
        some { para := para.block.id, span := ⟨word.index, word.index + forms.length⟩, why }
      else none
    single ++ multiword ++ lexicalFrom lexicon name exemptTechnical para rest

/-- The hits of the class `name` of the lexicon: each word of the document that is a member
of the class, and each run of words that is a multiword member. -/
def lexical (name : String) (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para => lexicalFrom doc.lexicon name false para para.words

/-- The hits of the class `name`, without the words that the lexicon registers as
`technical`: the owner or a reader decided that such a word is a term of the field in this
workspace. -/
def lexicalNonTechnical (name : String) (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para => lexicalFrom doc.lexicon name true para para.words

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
  doc.paras.flatMap fun para =>
    para.words.filterMap fun word =>
      if doc.lexicon.has name word.form || word.form.toList.any marks.contains then
        some { para := para.block.id, span := ⟨word.index, word.index + 1⟩
               why := s!"class {name}" }
      else none

end Baroco.Style
