import Baroco.Syntax.UD

/-!
# Tests for `Baroco.Syntax.UD`
-/

namespace BarocoTest.Syntax.UD

open Baroco.Syntax

/-! ## Parts of speech -/

#guard Upos.all.length = 17
#guard Upos.all.map (·.name) =
  ["ADJ", "ADP", "ADV", "AUX", "CCONJ", "DET", "INTJ", "NOUN", "NUM", "PART", "PRON", "PROPN",
   "PUNCT", "SCONJ", "SYM", "VERB", "X"]
#guard Upos.all.all fun tag => Upos.parse tag.name = some tag
#guard Upos.parse "NOUN" = some .noun && Upos.parse "X" = some .x
-- A tag is in capital letters, and no other text is a tag.
#guard ["noun", "Noun", "NN", "", "NOUN ", "VERB|AUX"].all (Upos.parse · |>.isNone)

/-! ## Relations -/

#guard Relation.universal.length = 37 && Relation.subtypes.length = 16
#guard Relation.all.length = 53
-- No two relations have one label.
#guard (Relation.all.map (·.name)).eraseDups.length = 53
#guard Relation.universal.map (·.name) =
  ["acl", "advcl", "advmod", "amod", "appos", "aux", "case", "cc", "ccomp", "clf", "compound",
   "conj", "cop", "csubj", "dep", "det", "discourse", "dislocated", "expl", "fixed", "flat",
   "goeswith", "iobj", "list", "mark", "nmod", "nsubj", "nummod", "obj", "obl", "orphan",
   "parataxis", "punct", "reparandum", "root", "vocative", "xcomp"]
#guard Relation.subtypes.map (·.name) =
  ["acl:relcl", "advcl:relcl", "aux:pass", "cc:preconj", "compound:prt", "csubj:outer",
   "csubj:pass", "det:predet", "flat:foreign", "nmod:desc", "nmod:poss", "nmod:unmarked",
   "nsubj:outer", "nsubj:pass", "obl:agent", "obl:unmarked"]

-- A universal relation is its own base, and a subtype has the relation before its colon.
#guard Relation.universal.all fun relation => relation.base = relation
#guard Relation.subtypes.all fun relation =>
  Relation.universal.contains relation.base &&
  relation.name.startsWith (relation.base.name ++ ":")
#guard Relation.nsubjPass.base = .nsubj && Relation.oblAgent.base = .obl

/-! ## The label of a relation -/

#guard Relation.all.all fun relation => readLabel relation.name = .known relation
#guard readLabel "nsubj" = .known .nsubj && readLabel "nsubj:pass" = .known .nsubjPass
-- A subtype that is not in the list: the label is read as its universal relation.
#guard readLabel "obl:tmod" = .unknownSubtype .obl "tmod"
#guard readLabel "nmod:npmod" = .unknownSubtype .nmod "npmod"
#guard readLabel "acl:relcl:x" = .unknownSubtype .acl "relcl:x"
#guard (readLabel "obl:tmod").relation = some .obl
#guard (readLabel "nsubj:pass").relation = some .nsubjPass
-- No relation: another word, a capital letter, an empty subtype, a subtype of no relation.
#guard ["subject", "ROOT", "Nsubj", "", "nsubj:", ":pass", "pass:nsubj", "nsubj pass", "_"].all
  fun label => readLabel label = .unknown
#guard (readLabel "subject").relation = none

/-! ## Features -/

#guard readFeatures "_" = some []
#guard readFeatures "Number=Sing" = some [("Number", "Sing")]
#guard readFeatures "Mood=Ind|Tense=Pres|VerbForm=Fin" =
  some [("Mood", "Ind"), ("Tense", "Pres"), ("VerbForm", "Fin")]
-- A value can have more than one part.
#guard readFeatures "Case=Acc,Nom|Number[psor]=Sing" =
  some [("Case", "Acc,Nom"), ("Number[psor]", "Sing")]
-- A text of another form, and a feature that the text has twice.
#guard ["", "Tense", "Tense=", "=Past", "Tense=Past|", "|Tense=Past", "Tense=Past||Mood=Ind",
        "Tense=Past|Tense=Pres", "__"].all (readFeatures · |>.isNone)

#guard (readFeatures "Mood=Ind|Tense=Pres|VerbForm=Fin").bind (·.get "VerbForm") = some "Fin"
#guard (readFeatures "Number=Sing").bind (·.get "VerbForm") = none

/-! ## The open classes -/

-- The six open classes of Universal Dependencies: the classes of the content words.
#guard (Upos.all.filter (·.isOpen)).map (·.name) = ["ADJ", "ADV", "INTJ", "NOUN", "PROPN", "VERB"]

/-! ## The kernel evaluates the readers -/

example : readLabel "obl:agent" = .known .oblAgent := by decide +kernel

example : readFeatures "Tense=Past|VerbForm=Fin" = some [("Tense", "Past"), ("VerbForm", "Fin")] := by
  decide +kernel

end BarocoTest.Syntax.UD
