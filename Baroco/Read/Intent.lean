import Baroco.Oblig.Kind
import Baroco.Read.Place
import Baroco.Sort

/-!
# The intent sheet

The intent sheet is the statement of the author of what a text is to say (the
specification, section 9.3): the thesis, the claims and what supports each
of them, what some words refer to, the opponents whose views the text gives,
and the senses of terms. The side of the author gives the sheet at any level
of detail, so each part is optional. A blind reader never sees the sheet. The
comparison of the sheet with a reading shows where the text does not say to
a reader what the author wants it to say.

A sheet names claims by id, and it names words by place. The checks
`READ-INTENT-*` make sure that each name names something:

* `READ-INTENT-ID`: an id names one claim, or one opponent;
* `READ-INTENT-RESOLVE`: a claim is supported by other claims of the sheet, an
  opponent has paragraphs of the document, and a referent is for an
  obligation of the kind `REF` of the document;
* `READ-INTENT-SPAN`: the words of the thesis, of a claim and of a referent are
  words of a paragraph of the document.

Each finding is an error. It rests on the layer of no reader: the sheet is
the word of the author.
-/

namespace Baroco.Read

open Baroco.Source
open Baroco.Report
open Baroco.Oblig

/-- The thesis of a text, as its author states it. -/
structure Thesis where
  /-- The thesis in the words of the author. -/
  gloss : String
  /-- The words of the text that state the thesis, if the author names them. The name on the
  wire is `at`. -/
  place : Option Place := none
  deriving DecidableEq, Repr

/-- A claim of a text, as its author states it. -/
structure Claim where
  /-- The id of the claim, if another claim names it as its support. -/
  id : Option String := none
  /-- The claim in the words of the author. -/
  gloss : String
  /-- The words of the text that make the claim, if the author names them. The name on the
  wire is `at`. -/
  place : Option Place := none
  /-- The ids of the claims that support this claim. -/
  supportedBy : List String := []
  deriving DecidableEq, Repr

/-- An opponent: somebody whose view the text gives and does not hold. -/
structure Opponent where
  /-- The id of the opponent, such as `humean`. -/
  id : String
  /-- The paragraphs that give the view of the opponent. -/
  paras : List ParaId
  deriving DecidableEq, Repr

/-- An intent sheet. -/
structure Intent where
  /-- The thesis. -/
  thesis : Option Thesis := none
  /-- The claims. -/
  claims : List Claim := []
  /-- What some words refer to: for the key of an obligation of the kind `REF`, the words of
  the antecedent. -/
  referents : List (Key × Place) := []
  /-- The opponents. -/
  opponents : List Opponent := []
  /-- The senses of terms: for a term, a note of the author. -/
  terms : List (String × String) := []
  deriving DecidableEq, Repr

namespace Intent

/-- The numbers of the parts of a sheet, as text: `a thesis, 2 claims, 1 referent, 1 opponent,
0 terms`. -/
def sizeText (intent : Intent) : String :=
  s!"{if intent.thesis.isSome then "a" else "no"} thesis, " ++
  s!"{counted intent.claims.length "claim"}, {counted intent.referents.length "referent"}, " ++
  s!"{counted intent.opponents.length "opponent"}, {counted intent.terms.length "term"}"

/-- The paragraphs whose words a sheet names: those of the places of the thesis, of the
claims and of the referents, and those of the obligations of the referents, in the order of
their numbers. The sheet depends on the text of each of them. -/
def namedParas (intent : Intent) : List ParaId :=
  let found :=
    (intent.thesis.bind (·.place)).toList.map (·.para) ++
    intent.claims.filterMap (·.place.map (·.para)) ++
    intent.referents.flatMap fun (key, place) => [key.para, place.para]
  sortBy (fun first second => first.number < second.number) found.eraseDups

/-- A finding of a check of the form of a sheet. -/
private def fault (check : String) (place : Option Place) (message : String)
    (evidence : List (String × Datum)) (repair : String) : Finding :=
  { check, severity := .error, place, message, evidence, repairs := [repair] }

/-- The name of a claim in a message, and the evidence that names it: the id of the claim, or
its number in the sheet from 1 if it has no id. -/
private def claimName (claim : Claim) (index : Nat) : String × (String × Datum) :=
  match claim.id with
  | some id => (s!"The claim \"{id}\"", ("claim", .text id))
  | none => (s!"The claim {index + 1}", ("claim", .count (index + 1)))

/-- The findings of `READ-INTENT-ID`: an id that names more than one claim, or more than one
opponent. -/
private def idFindings (intent : Intent) : List Finding :=
  let repeated (what : String) (ids : List String) : List Finding :=
    (ids.filter fun id => ids.count id > 1).eraseDups.map fun id =>
      fault "READ-INTENT-ID" none
        (s!"The id \"{id}\" names {ids.count id} {what}s of the intent sheet. An id names " ++
         s!"one {what}.")
        [("id", .text id), ("count", .count (ids.count id))]
        s!"Give each {what} an id of its own."
  repeated "claim" (intent.claims.filterMap (·.id)) ++
  repeated "opponent" (intent.opponents.map (·.id))

/-- The findings of `READ-INTENT-RESOLVE`: a support that is no claim of the sheet or that is
the claim itself, a paragraph of an opponent that the document does not have, and a referent
for an obligation that the document does not have. `refs` are the keys of the obligations of
the kind `REF` of the document. -/
private def resolveFindings (sizes : List (ParaId × Nat)) (refs : List Key) (intent : Intent) :
    List Finding :=
  let ids := intent.claims.filterMap (·.id)
  let ofClaims := intent.claims.zipIdx.flatMap fun (claim, index) =>
    let (subject, named) := claimName claim index
    let place := claim.place.bind (shownPlace sizes)
    claim.supportedBy.eraseDups.filterMap fun support =>
      if claim.id == some support then
        some <| fault "READ-INTENT-RESOLVE" place
          (s!"{subject} has the support \"{support}\": a claim does not support the claim " ++
           "itself.")
          [named, ("id", .text support)] "Remove the id from the field supported_by."
      else if ids.contains support then none
      else
        some <| fault "READ-INTENT-RESOLVE" place
          (s!"{subject} has the support \"{support}\", and the intent sheet has no claim " ++
           s!"\"{support}\".")
          [named, ("id", .text support)] "Give the claim in the field claims, or correct the id."
  let ofOpponents := intent.opponents.flatMap fun opponent =>
    (opponent.paras.eraseDups.filter fun para => (sizes.lookup para).isNone).map fun para =>
      fault "READ-INTENT-RESOLVE" none
        (s!"The opponent \"{opponent.id}\" has the paragraph {para}, and the document has no " ++
         "such paragraph.")
        [("opponent", .text opponent.id), ("para", .text para.toString)]
        "Give the ids of paragraphs of the document."
  let ofReferents := (intent.referents.filter fun (key, _) => !refs.contains key).map
    fun (key, _) =>
      fault "READ-INTENT-RESOLVE" (shownPlace sizes ⟨key.para, ⟨key.word, key.word + 1⟩⟩)
        (s!"The intent sheet has a referent for {key.toString}, and the document has no such " ++
         "obligation.")
        [("obligation", .text key.toString)]
        "Call obligations with the kind REF for the ids of the obligations, and correct the id."
  ofClaims ++ ofOpponents ++ ofReferents

/-- The finding of `READ-INTENT-SPAN` for a place of the thing `subject`, if the place is no
place of the document. `named` is the evidence that names the thing. -/
private def spanFinding (sizes : List (ParaId × Nat)) (subject : String)
    (named : List (String × Datum)) (place : Place) : Option Finding :=
  (placeProblem sizes place).map fun text =>
    fault "READ-INTENT-SPAN" none s!"{subject} has {text}" (named ++ placeEvidence place)
      placeRepair

/-- The findings of `READ-INTENT-SPAN`: the words of the thesis, of a claim or of a referent
that are no words of a paragraph of the document. -/
private def spanFindings (sizes : List (ParaId × Nat)) (intent : Intent) : List Finding :=
  ((intent.thesis.bind (·.place)).bind (spanFinding sizes "The thesis" [])).toList ++
  (intent.claims.zipIdx.filterMap fun (claim, index) =>
    let (subject, named) := claimName claim index
    claim.place.bind (spanFinding sizes subject [named])) ++
  (intent.referents.filterMap fun (key, place) =>
    spanFinding sizes s!"The referent for {key.toString}" [("obligation", .text key.toString)]
      place)

/-- The findings of the checks `READ-INTENT-*` for a sheet about a document with the blocks
`blocks`. `refs` are the keys of the obligations of the kind `REF` of the document. A sheet
with no finding is well-formed. -/
def validate (intent : Intent) (blocks : List Block) (refs : List Key) : List Finding :=
  let sizes := sizesOf blocks
  idFindings intent ++ resolveFindings sizes refs intent ++ spanFindings sizes intent

end Intent

/-- A stored intent sheet: a sheet, and the stamp of each paragraph whose words it names. -/
structure StoredIntent where
  /-- The sheet. -/
  intent : Intent
  /-- For a paragraph, the SHA-256 of its text when the server stored the sheet. -/
  stamps : List (ParaId × String)
  deriving DecidableEq, Repr

/-- A sheet with the stamp of each paragraph whose words it names. `stampOf` gives the stamp
of a paragraph of the document. -/
def Intent.stamped (intent : Intent) (stampOf : ParaId → Option String) : StoredIntent :=
  { intent, stamps := intent.namedParas.filterMap fun para => (stampOf para).map (para, ·) }

/-- The sheet without the places in the paragraphs `stale`, and without the paragraphs `gone`
of the opponents. A thesis or a claim keeps its gloss and loses its place: the author still
means it. A referent goes if its word or its antecedent is in a stale paragraph. An opponent
with no paragraph goes. -/
def Intent.without (intent : Intent) (stale gone : List ParaId) : Intent :=
  let kept (place : Option Place) : Option Place :=
    place.filter fun found => !stale.contains found.para
  { intent with
    thesis := intent.thesis.map fun thesis => { thesis with place := kept thesis.place }
    claims := intent.claims.map fun claim => { claim with place := kept claim.place }
    referents := intent.referents.filter fun (key, place) =>
      !stale.contains key.para && !stale.contains place.para
    opponents := intent.opponents.filterMap fun opponent =>
      let paras := opponent.paras.filter (!gone.contains ·)
      if paras.isEmpty then none else some { opponent with paras } }

/-- The part of a stored sheet that is current for a document, and the paragraphs that are
stale for the sheet, in the order of their numbers. A paragraph whose words the sheet names
is stale if the document has no such paragraph, or if its stamp is not the stamp of the
record. A paragraph of an opponent is stale if the document has no such paragraph. -/
def StoredIntent.current (stored : StoredIntent) (stampOf : ParaId → Option String) :
    Intent × List ParaId :=
  let stale := stored.intent.namedParas.filter fun para =>
    match stampOf para, stored.stamps.lookup para with
    | some now, some before => now != before
    | _, _ => true
  let gone := (stored.intent.opponents.flatMap (·.paras)).filter fun para =>
    (stampOf para).isNone
  (stored.intent.without stale gone,
   sortBy (fun first second => first.number < second.number) (stale ++ gone).eraseDups)

/-- The line of text about the intent sheet of a version: no sheet, or the numbers of the
parts of the current part of the stored sheet, with the paragraphs that are stale for it. -/
def sheetLine : Option (Intent × List ParaId) → String
  | none => "Intent sheet: none."
  | some (intent, stale) =>
    s!"Intent sheet: {intent.sizeText}" ++
    (if stale.isEmpty then "."
     else s!"; stale for {", ".intercalate (stale.map (·.toString))}.")

end Baroco.Read
