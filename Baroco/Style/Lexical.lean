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

/-- Is the word a member of the class `name`? The form of the word is a member, or the lemma
of the row `row` of the word in a syntax annotation is a member, or the lemma and the part
of speech of the row are a member with a part of speech. -/
private def isMember (lexicon : Lexicon) (name : String) (word : Word)
    (row : Option Syntax.Row) : Bool :=
  lexicon.has name word.form ||
  row.any fun found =>
    (lexicon.members name).contains (formKey found.lemma) ||
    (lexicon.tagged name).contains (formKey found.lemma, found.upos.name)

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
    let isTerm := lexicon.registerOf word.form == some .technical ||
      row.any fun found => lexicon.registerOf found.lemma == some .technical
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
