import Baroco.Style.Rule

/-!
# The lexical detector

Lexical rules share one detector. The detector takes the name of a class of
the lexicon, so a new banned word is a change of data.
-/

namespace Baroco.Style

open Baroco.Source

/-- The hits of a class in one paragraph: each word whose form is a member of the class. -/
private def lexicalIn (lexicon : Lexicon) (name : String) (para : Para) : List Hit :=
  para.words.filterMap fun word =>
    if lexicon.has name word.form then
      some { para := para.block.id, span := ⟨word.index, word.index + 1⟩, why := s!"class {name}" }
    else none

/-- The hits of the class `name` of the lexicon: each word of the document whose form is a
member of the class. -/
def lexical (name : String) (doc : Doc) : List Hit :=
  doc.paras.flatMap (lexicalIn doc.lexicon name)

end Baroco.Style
