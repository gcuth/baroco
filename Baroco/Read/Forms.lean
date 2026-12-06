import Baroco.Logic.Form
import Baroco.Read.Answer
import Baroco.Sort

/-!
# The forms of a reading

Layer L6 of a reading has the forms of its propositions (the specification,
sections 7.4 and 11.4):

* The signature declares each predicate and each constant of the forms.
* A proposition has its form as text in the language of the forms, or it has
  no form and a reason: the reader cannot state the proposition in the
  language.
* A form can have alternatives: other forms that a careful reader could give
  to the words. An alternative is `live` or `remote`.
* A liberty is a simplification that a form makes. The list is closed, and
  the liberty `other` has a note.
* The lexical map links a symbol of a form to the words that express it. A
  symbol with no words in the text is `implicit`.

A reading keeps a form as the text that the reader gave. The checks read the
form of the text for the signature of the reading (`Baroco.Logic.parse`), so
a later change of the signature changes what a text means, and the checks
find a text that is no form.
-/

namespace Baroco.Read

open Baroco.Source

/-- A simplification that a form makes. -/
inductive Liberty where
  /-- The form has no tense. -/
  | tenseDropped
  /-- The quantifiers of the form are about a smaller domain than the words. -/
  | domainRestricted
  /-- A generic sentence is a statement about each thing. -/
  | genericAsUniversal
  /-- A conditional of the text is the material conditional. -/
  | conditionalAsMaterial
  /-- An indefinite in the antecedent of a conditional is a universal quantifier. -/
  | donkeyAsUniversal
  /-- A definite description says that one thing exists, and only one. -/
  | definiteAsUniqueExistential
  /-- A definite description is a constant. -/
  | definiteAsConstant
  /-- A plural is a statement about each thing of the plural. -/
  | pluralAsDistributive
  /-- An event is a thing of the domain. -/
  | eventReified
  /-- A sentence about an attitude is an atom. -/
  | attitudeAsAtom
  /-- A vague word has a sharp boundary. -/
  | vagueAsSharp
  /-- The word `or` permits the two parts together. -/
  | orAsInclusive
  /-- The word `or` does not permit the two parts together. -/
  | orAsExclusive
  /-- A modal word of the text is not in the form. -/
  | modalDropped
  /-- Another simplification, with a note that says which. -/
  | other (note : String)
  deriving DecidableEq, Repr

namespace Liberty

/-- Each liberty with no note, in the order of the specification. -/
def plain : List Liberty :=
  [.tenseDropped, .domainRestricted, .genericAsUniversal, .conditionalAsMaterial,
   .donkeyAsUniversal, .definiteAsUniqueExistential, .definiteAsConstant, .pluralAsDistributive,
   .eventReified, .attitudeAsAtom, .vagueAsSharp, .orAsInclusive, .orAsExclusive, .modalDropped]

/-- The name on the wire of the liberty with a note. -/
def otherName : String := "other"

/-- The name of a liberty on the wire. -/
def name : Liberty → String
  | .tenseDropped => "tense-dropped"
  | .domainRestricted => "domain-restricted"
  | .genericAsUniversal => "generic-as-universal"
  | .conditionalAsMaterial => "conditional-as-material"
  | .donkeyAsUniversal => "donkey-as-universal"
  | .definiteAsUniqueExistential => "definite-as-unique-existential"
  | .definiteAsConstant => "definite-as-constant"
  | .pluralAsDistributive => "plural-as-distributive"
  | .eventReified => "event-reified"
  | .attitudeAsAtom => "attitude-as-atom"
  | .vagueAsSharp => "vague-as-sharp"
  | .orAsInclusive => "or-as-inclusive"
  | .orAsExclusive => "or-as-exclusive"
  | .modalDropped => "modal-dropped"
  | .other _ => otherName

/-- The liberty with no note that has the name `name`. -/
def parse (name : String) : Option Liberty := plain.find? (·.name == name)

end Liberty

/-- An entry of the lexical map of a form: a symbol, and the words that express it. -/
structure LexEntry where
  /-- The symbol: a predicate or a constant of the signature. -/
  sym : String
  /-- The words that express the symbol. A symbol with no words in the text is implicit. -/
  place : Option Place
  deriving DecidableEq, Repr

/-- An alternative of a form: another form that a careful reader could give to the words. -/
structure FormAlt where
  /-- The other form, as text. -/
  text : String
  /-- How probable the other form is. -/
  status : Status
  /-- Why the reader names it. -/
  why : String := ""
  deriving DecidableEq, Repr

/-- The form of a proposition. -/
structure PropForm where
  /-- The id of the proposition. -/
  prop : String
  /-- The form as text, or nothing if the reader cannot state the proposition in the
  language of the forms. -/
  text : Option String
  /-- For a proposition with no form: why the reader cannot state it. -/
  reason : String := ""
  /-- The alternatives. -/
  alts : List FormAlt := []
  /-- The simplifications that the form makes. -/
  liberties : List Liberty := []
  /-- The lexical map. -/
  lex : List LexEntry := []
  deriving DecidableEq, Repr

/-- Each text of a form of a proposition: its own form, and then its alternatives. -/
def PropForm.texts (form : PropForm) : List String :=
  form.text.toList ++ form.alts.map (·.text)

/-- Layer L6 of a reading: the signature, and the forms of the propositions. -/
structure Forms where
  /-- The signature. -/
  sig : Logic.Signature := {}
  /-- The forms, in the order of the ids of their propositions. -/
  props : List PropForm := []
  /-- The bridge premises that the reader proposes for the gaps of steps: the id of a step,
  and the texts of the forms, in the order of the ids of the steps. A bridge premise is a
  premise that the text does not state, and that the step needs to be valid. -/
  bridges : List (String × List String) := []
  deriving DecidableEq, Repr

namespace Forms

/-- Has the layer nothing: no symbol, no form and no bridge premise? -/
def isEmpty (forms : Forms) : Bool :=
  forms.sig.preds.isEmpty && forms.sig.consts.isEmpty && forms.sig.modals.isEmpty &&
    forms.props.isEmpty && forms.bridges.isEmpty

/-- The texts of the bridge premises that the reader proposes for the step with the id
`step`. -/
def bridgesOf (forms : Forms) (step : String) : List String :=
  (forms.bridges.lookup step).getD []

/-- The form of the proposition with the id `prop`, if the layer has one. -/
def of? (forms : Forms) (prop : String) : Option PropForm := forms.props.find? (·.prop == prop)

/-- The stored layer with the layer of a call. A symbol of the call takes the place of the
stored symbol with its name, a form of the call takes the place of the stored form of its
proposition, and the bridge premises of a step of the call take the place of the stored ones
of this step. A stored form goes if its proposition is one of the ids `remove`, and the
stored bridge premises of a step go if the step is one of the ids `steps`. A step with no
bridge premise has no line. The symbols are then in the order of their names, the forms in
the order of the ids of their propositions, and the bridge premises in the order of the ids
of their steps. -/
def merged (stored sent : Forms) (remove : List String := []) (steps : List String := []) :
    Forms :=
  let kept {α : Type} (key : α → String) (old new : List α) : List α :=
    old.filter fun item => !new.any fun other => key other == key item
  { sig :=
      { preds := Baroco.sortBy (fun first second => first.name < second.name)
          (kept (·.name) stored.sig.preds sent.sig.preds ++ sent.sig.preds)
        consts := Baroco.sortBy (fun first second => first.name < second.name)
          (kept (·.name) stored.sig.consts sent.sig.consts ++ sent.sig.consts)
        modals := Baroco.sortBy (fun first second => first.name < second.name)
          (kept (·.name) stored.sig.modals sent.sig.modals ++ sent.sig.modals) }
    props := Baroco.sortBy (fun first second => first.prop < second.prop)
      (kept (·.prop) (stored.props.filter (!remove.contains ·.prop)) sent.props ++ sent.props)
    bridges := Baroco.sortBy (fun first second => first.1 < second.1)
      ((kept (·.1) (stored.bridges.filter (!steps.contains ·.1)) sent.bridges ++
        sent.bridges).filter (!·.2.isEmpty)) }

/-- The paragraphs of the words that the lexical maps of the forms name. -/
def namedParas (forms : Forms) : List ParaId :=
  forms.props.flatMap fun form => form.lex.filterMap fun entry => entry.place.map (·.para)

end Forms

end Baroco.Read
