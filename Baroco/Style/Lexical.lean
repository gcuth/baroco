import Baroco.Style.Rule

/-!
# The lexical detector

Lexical rules share one detector. The detector takes the name of a class of
the lexicon, so a new banned word or phrase is a change of data.
-/

namespace Baroco.Style

open Baroco.Source

/-- Do the words start with the forms `forms`? Each word is compared by its key. -/
def startsWith (forms : List String) (words : List Word) : Bool :=
  match forms, words with
  | [], _ => true
  | _ :: _, [] => false
  | form :: more, word :: rest => word.key == form && startsWith more rest

/-- The hits of a class from the first of `words` on. A word gives a hit if its form is a
member of the class, and for each multiword member that starts at the word. With
`exemptTechnical`, a word whose register is `technical` gives no hit. -/
private def lexicalFrom (lexicon : Lexicon) (name : String) (exemptTechnical : Bool)
    (para : ParaId) : List Word → List Hit
  | [] => []
  | word :: rest =>
    let why := s!"class {name}"
    let exempt := exemptTechnical && lexicon.registerOf word.form == some .technical
    let single : List Hit :=
      if lexicon.has name word.form && !exempt then
        [{ para, span := ⟨word.index, word.index + 1⟩, why }]
      else []
    let multiword : List Hit := (lexicon.phrases name).filterMap fun forms =>
      if startsWith forms (word :: rest) then
        some { para, span := ⟨word.index, word.index + forms.length⟩, why }
      else none
    single ++ multiword ++ lexicalFrom lexicon name exemptTechnical para rest

/-- The hits of the class `name` of the lexicon: each word of the document whose form is a
member of the class, and each run of words that is a multiword member. -/
def lexical (name : String) (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para => lexicalFrom doc.lexicon name false para.block.id para.words

/-- The hits of the class `name`, without the words that the lexicon registers as
`technical`: the owner or a reader decided that such a word is a term of the field in this
workspace. -/
def lexicalNonTechnical (name : String) (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para => lexicalFrom doc.lexicon name true para.block.id para.words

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
