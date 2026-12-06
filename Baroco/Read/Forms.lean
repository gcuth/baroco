import Baroco.Logic.Form
import Baroco.Read.Answer
import Baroco.Sort

/-!
# Forms

Layer L6 of a reading holds the forms of its propositions:

* The signature declares every predicate, constant and modality the forms
  use.
* A proposition has a form, written as text in the language of the forms, or
  no form and a reason why the reader cannot state it in that language.
* A form can have alternatives: other forms that a careful reader could give
  the same words. An alternative is `live` or `remote`.
* A liberty is a simplification that a form makes. The list of liberties is
  closed; the liberty `other` carries a note.
* The lexical map links each symbol of a form to the words that express it.
  A symbol with no words in the text is `implicit`.

A reading keeps each form as the text the reader wrote. The checks parse that
text against the reading's signature (`Baroco.Logic.parse`), so a later change
to the signature changes what the text means, and the checks catch a text
that no longer parses.
-/

namespace Baroco.Read

open Baroco.Source

/-- A simplification that a form makes. -/
inductive Liberty where
  /-- The form has no tense. -/
  | tenseDropped
  /-- The quantifiers of the form range over a smaller domain than the words do. -/
  | domainRestricted
  /-- A generic sentence becomes a statement about every thing. -/
  | genericAsUniversal
  /-- A conditional in the text becomes the material conditional. -/
  | conditionalAsMaterial
  /-- An indefinite in the antecedent of a conditional becomes a universal quantifier. -/
  | donkeyAsUniversal
  /-- A definite description says that exactly one thing exists. -/
  | definiteAsUniqueExistential
  /-- A definite description becomes a constant. -/
  | definiteAsConstant
  /-- A plural becomes a statement about every member of the plural. -/
  | pluralAsDistributive
  /-- An event becomes an object of the domain. -/
  | eventReified
  /-- A sentence about an attitude becomes an atom. -/
  | attitudeAsAtom
  /-- A vague word gets a sharp boundary. -/
  | vagueAsSharp
  /-- The word `or` allows both parts together. -/
  | orAsInclusive
  /-- The word `or` excludes both parts together. -/
  | orAsExclusive
  /-- A modal word in the text is left out of the form. -/
  | modalDropped
  /-- Any other simplification, with a note that names it. -/
  | other (note : String)
  deriving DecidableEq, Repr

namespace Liberty

/-- Every liberty that takes no note. -/
def plain : List Liberty :=
  [.tenseDropped, .domainRestricted, .genericAsUniversal, .conditionalAsMaterial,
   .donkeyAsUniversal, .definiteAsUniqueExistential, .definiteAsConstant, .pluralAsDistributive,
   .eventReified, .attitudeAsAtom, .vagueAsSharp, .orAsInclusive, .orAsExclusive, .modalDropped]

/-- Wire name of the liberty that takes a note. -/
def otherName : String := "other"

/-- Wire name of a liberty. -/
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

/-- Parses the wire name of a liberty that takes no note. -/
def parse (name : String) : Option Liberty := plain.find? (·.name == name)

end Liberty

/-- An entry in the lexical map of a form: a symbol and the words that express it. -/
structure LexEntry where
  /-- The symbol: a predicate or a constant of the signature. -/
  sym : String
  /-- The words that express the symbol, or `none` for a symbol that is implicit. -/
  place : Option Place
  deriving DecidableEq, Repr

/-- An alternative to a form: another form that a careful reader could give the words. -/
structure FormAlt where
  /-- The other form, as text. -/
  text : String
  /-- How probable the other form is. -/
  status : Status
  /-- Why the reader mentions it. -/
  why : String := ""
  deriving DecidableEq, Repr

/-- The form of a proposition. -/
structure PropForm where
  /-- Id of the proposition. -/
  prop : String
  /-- The form as text, or `none` if the reader cannot state the proposition in the language
  of the forms. -/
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

/-- Every form text of a proposition: its own form first, then its alternatives. -/
def PropForm.texts (form : PropForm) : List String :=
  form.text.toList ++ form.alts.map (·.text)

/-- Layer L6 of a reading: the signature and the forms of the propositions. -/
structure Forms where
  /-- The signature. -/
  sig : Logic.Signature := {}
  /-- The forms, sorted by proposition id. -/
  props : List PropForm := []
  /-- Bridge premises the reader proposes to close the gaps of steps: a step id with the form
  texts, sorted by step id. A bridge premise is a premise that the text does not state but
  that the step needs to be valid. -/
  bridges : List (String × List String) := []
  deriving DecidableEq, Repr

namespace Forms

/-- Whether the layer is empty: no symbol, no form and no bridge premise. -/
def isEmpty (forms : Forms) : Bool :=
  forms.sig.preds.isEmpty && forms.sig.consts.isEmpty && forms.sig.modals.isEmpty &&
    forms.props.isEmpty && forms.bridges.isEmpty

/-- Texts of the bridge premises the reader proposes for the step `step`. -/
def bridgesOf (forms : Forms) (step : String) : List String :=
  (forms.bridges.lookup step).getD []

/-- The form of the proposition `prop`, if the layer has one. -/
def of? (forms : Forms) (prop : String) : Option PropForm := forms.props.find? (·.prop == prop)

/-- Merges the layer sent in a call into the stored layer. A symbol in the call replaces the
stored symbol of the same name, a form replaces the stored form of its proposition, and the
bridge premises of a step replace the stored ones for that step. Stored forms of the
propositions in `remove` are dropped, and so are stored bridge premises of the steps in
`steps`. A step left with no bridge premise gets no entry. Symbols end up sorted by name,
forms by proposition id, and bridge premises by step id. -/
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

/-- Paragraphs of the words named in the lexical maps of the forms. -/
def namedParas (forms : Forms) : List ParaId :=
  forms.props.flatMap fun form => form.lex.filterMap fun entry => entry.place.map (·.para)

end Forms

end Baroco.Read
