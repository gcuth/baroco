import Baroco.Source.Bytes

/-!
# Universal Dependencies

A syntax annotation gives every word a part of speech, features, a head and a
relation to its head, following the Universal Dependencies scheme. This module
defines the closed lists of the scheme that the checks read:

* the 17 parts of speech (UPOS);
* the 37 universal relations;
* the relation subtypes that the Universal Dependencies documentation lists
  for English.

A relation label whose subtype is not in the list is read as its universal
relation, and the result of reading the label records this.

The features of a word are pairs of a name and a value. The checks read some
of them by name, for example `VerbForm`.
-/

namespace Baroco.Syntax

open Baroco.Source

/-- A part of speech: one of the 17 UPOS tags. -/
inductive Upos where
  /-- The tag `ADJ`. -/
  | adj
  /-- The tag `ADP`. -/
  | adp
  /-- The tag `ADV`. -/
  | adv
  /-- The tag `AUX`. -/
  | aux
  /-- The tag `CCONJ`. -/
  | cconj
  /-- The tag `DET`. -/
  | det
  /-- The tag `INTJ`. -/
  | intj
  /-- The tag `NOUN`. -/
  | noun
  /-- The tag `NUM`. -/
  | num
  /-- The tag `PART`. -/
  | part
  /-- The tag `PRON`. -/
  | pron
  /-- The tag `PROPN`. -/
  | propn
  /-- The tag `PUNCT`. -/
  | punct
  /-- The tag `SCONJ`. -/
  | sconj
  /-- The tag `SYM`. -/
  | sym
  /-- The tag `VERB`. -/
  | verb
  /-- The tag `X`. -/
  | x
  deriving DecidableEq, Repr

/-- Every part of speech, in tag order. -/
def Upos.all : List Upos :=
  [.adj, .adp, .adv, .aux, .cconj, .det, .intj, .noun, .num,
   .part, .pron, .propn, .punct, .sconj, .sym, .verb, .x]

/-- The tag of a part of speech, such as `NOUN`. -/
def Upos.name : Upos → String
  | .adj => "ADJ"
  | .adp => "ADP"
  | .adv => "ADV"
  | .aux => "AUX"
  | .cconj => "CCONJ"
  | .det => "DET"
  | .intj => "INTJ"
  | .noun => "NOUN"
  | .num => "NUM"
  | .part => "PART"
  | .pron => "PRON"
  | .propn => "PROPN"
  | .punct => "PUNCT"
  | .sconj => "SCONJ"
  | .sym => "SYM"
  | .verb => "VERB"
  | .x => "X"

/-- The part of speech with the tag `name`. -/
def Upos.parse (name : String) : Option Upos := Upos.all.find? (·.name == name)

/-- Whether the part of speech is an open class: a class of content words to which a language
adds new words. Universal Dependencies has six open classes. -/
def Upos.isOpen : Upos → Bool
  | .adj | .adv | .intj | .noun | .propn | .verb => true
  | .adp | .aux | .cconj | .det | .num | .part | .pron | .punct | .sconj | .sym | .x => false

/-- The relation of a word to its head: one of the 37 universal relations, or one of the
English subtypes. -/
inductive Relation where
  /-- The relation `acl`. -/
  | acl
  /-- The relation `advcl`. -/
  | advcl
  /-- The relation `advmod`. -/
  | advmod
  /-- The relation `amod`. -/
  | amod
  /-- The relation `appos`. -/
  | appos
  /-- The relation `aux`. -/
  | aux
  /-- The relation `case`. -/
  | case
  /-- The relation `cc`. -/
  | cc
  /-- The relation `ccomp`. -/
  | ccomp
  /-- The relation `clf`. -/
  | clf
  /-- The relation `compound`. -/
  | compound
  /-- The relation `conj`. -/
  | conj
  /-- The relation `cop`. -/
  | cop
  /-- The relation `csubj`. -/
  | csubj
  /-- The relation `dep`. -/
  | dep
  /-- The relation `det`. -/
  | det
  /-- The relation `discourse`. -/
  | discourse
  /-- The relation `dislocated`. -/
  | dislocated
  /-- The relation `expl`. -/
  | expl
  /-- The relation `fixed`. -/
  | fixed
  /-- The relation `flat`. -/
  | flat
  /-- The relation `goeswith`. -/
  | goeswith
  /-- The relation `iobj`. -/
  | iobj
  /-- The relation `list`. -/
  | list
  /-- The relation `mark`. -/
  | mark
  /-- The relation `nmod`. -/
  | nmod
  /-- The relation `nsubj`. -/
  | nsubj
  /-- The relation `nummod`. -/
  | nummod
  /-- The relation `obj`. -/
  | obj
  /-- The relation `obl`. -/
  | obl
  /-- The relation `orphan`. -/
  | orphan
  /-- The relation `parataxis`. -/
  | parataxis
  /-- The relation `punct`. -/
  | punct
  /-- The relation `reparandum`. -/
  | reparandum
  /-- The relation `root`. -/
  | root
  /-- The relation `vocative`. -/
  | vocative
  /-- The relation `xcomp`. -/
  | xcomp
  /-- The relation `acl:relcl`. -/
  | aclRelcl
  /-- The relation `advcl:relcl`. -/
  | advclRelcl
  /-- The relation `aux:pass`. -/
  | auxPass
  /-- The relation `cc:preconj`. -/
  | ccPreconj
  /-- The relation `compound:prt`. -/
  | compoundPrt
  /-- The relation `csubj:outer`. -/
  | csubjOuter
  /-- The relation `csubj:pass`. -/
  | csubjPass
  /-- The relation `det:predet`. -/
  | detPredet
  /-- The relation `flat:foreign`. -/
  | flatForeign
  /-- The relation `nmod:desc`. -/
  | nmodDesc
  /-- The relation `nmod:poss`. -/
  | nmodPoss
  /-- The relation `nmod:unmarked`. -/
  | nmodUnmarked
  /-- The relation `nsubj:outer`. -/
  | nsubjOuter
  /-- The relation `nsubj:pass`. -/
  | nsubjPass
  /-- The relation `obl:agent`. -/
  | oblAgent
  /-- The relation `obl:unmarked`. -/
  | oblUnmarked
  deriving DecidableEq, Repr

/-- The 37 universal relations, in the order of their labels. -/
def Relation.universal : List Relation :=
  [.acl, .advcl, .advmod, .amod, .appos, .aux, .case, .cc,
   .ccomp, .clf, .compound, .conj, .cop, .csubj, .dep, .det,
   .discourse, .dislocated, .expl, .fixed, .flat, .goeswith, .iobj, .list,
   .mark, .nmod, .nsubj, .nummod, .obj, .obl, .orphan, .parataxis,
   .punct, .reparandum, .root, .vocative, .xcomp]

/-- The English subtypes, in the order of their labels. -/
def Relation.subtypes : List Relation :=
  [.aclRelcl, .advclRelcl, .auxPass, .ccPreconj, .compoundPrt,
   .csubjOuter, .csubjPass, .detPredet, .flatForeign, .nmodDesc,
   .nmodPoss, .nmodUnmarked, .nsubjOuter, .nsubjPass, .oblAgent,
   .oblUnmarked]

/-- Every relation: the universal relations, then the subtypes. -/
def Relation.all : List Relation := Relation.universal ++ Relation.subtypes

/-- The label of a relation, such as `nsubj` or `nsubj:pass`. -/
def Relation.name : Relation → String
  | .acl => "acl"
  | .advcl => "advcl"
  | .advmod => "advmod"
  | .amod => "amod"
  | .appos => "appos"
  | .aux => "aux"
  | .case => "case"
  | .cc => "cc"
  | .ccomp => "ccomp"
  | .clf => "clf"
  | .compound => "compound"
  | .conj => "conj"
  | .cop => "cop"
  | .csubj => "csubj"
  | .dep => "dep"
  | .det => "det"
  | .discourse => "discourse"
  | .dislocated => "dislocated"
  | .expl => "expl"
  | .fixed => "fixed"
  | .flat => "flat"
  | .goeswith => "goeswith"
  | .iobj => "iobj"
  | .list => "list"
  | .mark => "mark"
  | .nmod => "nmod"
  | .nsubj => "nsubj"
  | .nummod => "nummod"
  | .obj => "obj"
  | .obl => "obl"
  | .orphan => "orphan"
  | .parataxis => "parataxis"
  | .punct => "punct"
  | .reparandum => "reparandum"
  | .root => "root"
  | .vocative => "vocative"
  | .xcomp => "xcomp"
  | .aclRelcl => "acl:relcl"
  | .advclRelcl => "advcl:relcl"
  | .auxPass => "aux:pass"
  | .ccPreconj => "cc:preconj"
  | .compoundPrt => "compound:prt"
  | .csubjOuter => "csubj:outer"
  | .csubjPass => "csubj:pass"
  | .detPredet => "det:predet"
  | .flatForeign => "flat:foreign"
  | .nmodDesc => "nmod:desc"
  | .nmodPoss => "nmod:poss"
  | .nmodUnmarked => "nmod:unmarked"
  | .nsubjOuter => "nsubj:outer"
  | .nsubjPass => "nsubj:pass"
  | .oblAgent => "obl:agent"
  | .oblUnmarked => "obl:unmarked"

/-- The universal relation of a relation: the relation itself, or the relation that a subtype
refines. -/
def Relation.base : Relation → Relation
  | .aclRelcl => .acl
  | .advclRelcl => .advcl
  | .auxPass => .aux
  | .ccPreconj => .cc
  | .compoundPrt => .compound
  | .csubjOuter => .csubj
  | .csubjPass => .csubj
  | .detPredet => .det
  | .flatForeign => .flat
  | .nmodDesc => .nmod
  | .nmodPoss => .nmod
  | .nmodUnmarked => .nmod
  | .nsubjOuter => .nsubj
  | .nsubjPass => .nsubj
  | .oblAgent => .obl
  | .oblUnmarked => .obl
  | relation => relation

/-- The result of reading a relation label. -/
inductive Label where
  /-- A relation from the closed lists. -/
  | known (relation : Relation)
  /-- A universal relation with a subtype that is not in the list. The label is read as the
  universal relation `base`. -/
  | unknownSubtype (base : Relation) (subtype : String)
  /-- Not a relation. -/
  | unknown
  deriving DecidableEq, Repr

/-- Reads a relation label. Labels are lower case, so a label with a capital letter is not a
relation. -/
def readLabel (label : String) : Label :=
  match Relation.all.find? (·.name == label) with
  | some relation => .known relation
  | none =>
    match label.toList.span (· != ':') with
    | (base, ':' :: subtype) =>
      match Relation.universal.find? (·.name == String.ofList base) with
      | some relation =>
        if subtype.isEmpty then .unknown else .unknownSubtype relation (String.ofList subtype)
      | none => .unknown
    | _ => .unknown

/-- The relation that a label is read as, if there is one. -/
def Label.relation : Label → Option Relation
  | .known relation => some relation
  | .unknownSubtype base _ => some base
  | .unknown => none

/-- The features of a word: pairs of a name and a value, such as `Tense` and `Past`. -/
abbrev Features := List (String × String)

/-- The value of the feature `name`. -/
def Features.get (features : Features) (name : String) : Option String := features.lookup name

/-- Parses one feature: a name, `=` and a value, each at least one character long. -/
private def readFeature (text : List Char) : Option (String × String) :=
  match text.span (· != '=') with
  | (name, '=' :: value) =>
    if name.isEmpty || value.isEmpty then none else some (String.ofList name, String.ofList value)
  | _ => none

/-- Parses the features of a word as CoNLL-U writes them: `_` for none, or features separated
by `|`, as in `Mood=Ind|Tense=Pres`. Returns `none` for text of any other form, or when a
feature occurs twice. -/
def readFeatures (text : String) : Option Features :=
  if text == "_" then some []
  else
    let features := (splitAt '|' text.toList).mapM readFeature
    features.filter fun pairs => (pairs.map (·.1)).eraseDups.length == pairs.length

end Baroco.Syntax
