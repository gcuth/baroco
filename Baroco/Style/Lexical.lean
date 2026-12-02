import Baroco.Style.Rule

/-!
# The lexical detector

Lexical rules share one detector. The detector takes the name of a class of
the lexicon, so a new banned word or phrase is a change of data.
-/

namespace Baroco.Style

open Baroco.Source

/-- Do the words start with the forms `forms`, compared in lower case? -/
def startsWith (forms : List String) (words : List Word) : Bool :=
  match forms, words with
  | [], _ => true
  | _ :: _, [] => false
  | form :: more, word :: rest => word.form.toLower == form && startsWith more rest

/-- The hits of a class from the first of `words` on. A word gives a hit if its form is a
member of the class, and for each multiword member that starts at the word. -/
private def lexicalFrom (lexicon : Lexicon) (name : String) (para : ParaId) :
    List Word → List Hit
  | [] => []
  | word :: rest =>
    let why := s!"class {name}"
    let single : List Hit :=
      if lexicon.has name word.form then [{ para, span := ⟨word.index, word.index + 1⟩, why }]
      else []
    let multiword : List Hit := (lexicon.phrases name).filterMap fun forms =>
      if startsWith forms (word :: rest) then
        some { para, span := ⟨word.index, word.index + forms.length⟩, why }
      else none
    single ++ multiword ++ lexicalFrom lexicon name para rest

/-- The hits of the class `name` of the lexicon: each word of the document whose form is a
member of the class, and each run of words that is a multiword member. -/
def lexical (name : String) (doc : Doc) : List Hit :=
  doc.paras.flatMap fun para => lexicalFrom doc.lexicon name para.block.id para.words

end Baroco.Style
