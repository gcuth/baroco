import Baroco.Oblig.Kind
import Baroco.Read.Place
import Baroco.Sort

/-!
# Intent sheets

The intent sheet is the author's own statement of what a text should say: the
thesis, the claims and what supports each, what certain words refer to, the
opponents whose views the text presents, and the senses of terms. The author's
side may fill in the sheet at any level of detail, so every part is optional.
A blind reader never sees the sheet. Comparing the sheet with a reading shows
where the text fails to tell a reader what the author meant.

A sheet names claims by id and words by place. The `READ-INTENT-*` checks make
sure every name refers to something:

* `READ-INTENT-ID`: each id names exactly one claim or one opponent;
* `READ-INTENT-RESOLVE`: a claim is supported only by other claims in the
  sheet, an opponent's paragraphs exist in the document, and every referent
  belongs to a `REF` obligation of the document;
* `READ-INTENT-SPAN`: the words of the thesis, of each claim and of each
  referent lie in a paragraph of the document.

Every finding is an error. None rests on a reader's layer, because the sheet
is the author's word.
-/

namespace Baroco.Read

open Baroco.Source
open Baroco.Report
open Baroco.Oblig

/-- The thesis of a text, as its author states it. -/
structure Thesis where
  /-- The thesis in the author's words. -/
  gloss : String
  /-- The words of the text that state the thesis, if the author names them. Wire name:
  `at`. -/
  place : Option Place := none
  deriving DecidableEq, Repr

/-- A claim of a text, as its author states it. -/
structure Claim where
  /-- Id of the claim, needed only if another claim cites it as support. -/
  id : Option String := none
  /-- The claim in the author's words. -/
  gloss : String
  /-- The words of the text that make the claim, if the author names them. Wire name:
  `at`. -/
  place : Option Place := none
  /-- Ids of the claims that support this one. -/
  supportedBy : List String := []
  deriving DecidableEq, Repr

/-- An opponent: someone whose view the text presents without holding it. -/
structure Opponent where
  /-- Id of the opponent, such as `humean`. -/
  id : String
  /-- The paragraphs that present the opponent's view. -/
  paras : List ParaId
  deriving DecidableEq, Repr

/-- An intent sheet. -/
structure Intent where
  /-- The thesis. -/
  thesis : Option Thesis := none
  /-- The claims. -/
  claims : List Claim := []
  /-- What certain words refer to: the key of a `REF` obligation, with the words of its
  antecedent. -/
  referents : List (Key × Place) := []
  /-- The opponents. -/
  opponents : List Opponent := []
  /-- The senses of terms: each term with the author's note on it. -/
  terms : List (String × String) := []
  deriving DecidableEq, Repr

namespace Intent

/-- Counts of the parts of a sheet, as text: `a thesis, 2 claims, 1 referent, 1 opponent,
0 terms`. -/
def sizeText (intent : Intent) : String :=
  s!"{if intent.thesis.isSome then "a" else "no"} thesis, " ++
  s!"{counted intent.claims.length "claim"}, {counted intent.referents.length "referent"}, " ++
  s!"{counted intent.opponents.length "opponent"}, {counted intent.terms.length "term"}"

/-- Paragraphs whose words a sheet names, in numeric order: those of the places of the thesis,
the claims and the referents, and those of the referents' obligations. The sheet depends on
the text of each of them. -/
def namedParas (intent : Intent) : List ParaId :=
  let found :=
    (intent.thesis.bind (·.place)).toList.map (·.para) ++
    intent.claims.filterMap (·.place.map (·.para)) ++
    intent.referents.flatMap fun (key, place) => [key.para, place.para]
  sortBy (fun first second => first.number < second.number) found.eraseDups

/-- A finding of one of the form checks of a sheet. -/
private def fault (check : String) (place : Option Place) (message : String)
    (evidence : List (String × Datum)) (repair : String) : Finding :=
  { check, severity := .error, place, message, evidence, repairs := [repair] }

/-- How a message names a claim, and the evidence entry that identifies it: the claim's id,
or, if it has none, its position in the sheet counting from 1. -/
private def claimName (claim : Claim) (index : Nat) : String × (String × Datum) :=
  match claim.id with
  | some id => (s!"The claim \"{id}\"", ("claim", .text id))
  | none => (s!"The claim {index + 1}", ("claim", .count (index + 1)))

/-- Reports `READ-INTENT-ID` for every id shared by more than one claim or more than one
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

/-- Reports `READ-INTENT-RESOLVE` for a support that is not a claim of the sheet or is the
claim itself, an opponent's paragraph that the document lacks, and a referent for an
obligation that the document lacks. `refs` are the keys of the document's `REF`
obligations. -/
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

/-- Reports `READ-INTENT-SPAN` if the place of `subject` lies outside the document. `named` is
the evidence that identifies the subject. -/
private def spanFinding (sizes : List (ParaId × Nat)) (subject : String)
    (named : List (String × Datum)) (place : Place) : Option Finding :=
  (placeProblem sizes place).map fun text =>
    fault "READ-INTENT-SPAN" none s!"{subject} has {text}" (named ++ placeEvidence place)
      placeRepair

/-- Reports `READ-INTENT-SPAN` for the thesis, a claim or a referent whose words do not lie in
a paragraph of the document. -/
private def spanFindings (sizes : List (ParaId × Nat)) (intent : Intent) : List Finding :=
  ((intent.thesis.bind (·.place)).bind (spanFinding sizes "The thesis" [])).toList ++
  (intent.claims.zipIdx.filterMap fun (claim, index) =>
    let (subject, named) := claimName claim index
    claim.place.bind (spanFinding sizes subject [named])) ++
  (intent.referents.filterMap fun (key, place) =>
    spanFinding sizes s!"The referent for {key.toString}" [("obligation", .text key.toString)]
      place)

/-- Runs the `READ-INTENT-*` checks on a sheet about the document made of `blocks`. `refs` are
the keys of the document's `REF` obligations. A sheet with no finding is well-formed. -/
def validate (intent : Intent) (blocks : List Block) (refs : List Key) : List Finding :=
  let sizes := sizesOf blocks
  idFindings intent ++ resolveFindings sizes refs intent ++ spanFindings sizes intent

end Intent

/-- An intent sheet as stored, with the stamp of every paragraph whose words it names. -/
structure StoredIntent where
  /-- The sheet. -/
  intent : Intent
  /-- For each named paragraph, the SHA-256 of its text when the server stored the sheet. -/
  stamps : List (ParaId × String)
  deriving DecidableEq, Repr

/-- Stamps every paragraph whose words a sheet names. `stampOf` returns the stamp of a
paragraph of the document. -/
def Intent.stamped (intent : Intent) (stampOf : ParaId → Option String) : StoredIntent :=
  { intent, stamps := intent.namedParas.filterMap fun para => (stampOf para).map (para, ·) }

/-- Removes from a sheet the places in the `stale` paragraphs, and the `gone` paragraphs from
the opponents. A thesis or claim keeps its gloss but loses its place, since the author still
means it. A referent goes if its word or its antecedent lies in a stale paragraph. An
opponent left with no paragraph goes. -/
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

/-- Splits a stored sheet into the part that is current for a document and the paragraphs
that are stale for it, in numeric order. A paragraph whose words the sheet names is stale if
the document lacks it or its stamp differs from the stored one. An opponent's paragraph is
stale if the document lacks it. -/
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

/-- The status line for the intent sheet of a version: either no sheet, or the part counts of
the current sheet followed by the paragraphs that are stale for it. -/
def sheetLine : Option (Intent × List ParaId) → String
  | none => "Intent sheet: none."
  | some (intent, stale) =>
    s!"Intent sheet: {intent.sizeText}" ++
    (if stale.isEmpty then "."
     else s!"; stale for {", ".intercalate (stale.map (·.toString))}.")

end Baroco.Read
