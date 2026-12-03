import Baroco.Read.Intent

/-!
# Tests for `Baroco.Read.Intent`
-/

namespace BarocoTest.Read.Intent

open Baroco
open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Report

/-- The blocks of the tests: the paragraph of the worked example of the specification, which
has 34 words, and a paragraph of three words. -/
def blocks : List Block :=
  segment ("Every event has a cause. So there is something that caused every event. " ++
    "If something caused every event, it existed before anything else. " ++
    "Therefore something existed before anything else.\n\nIt follows.").toList

/-- A place of a paragraph. -/
def place (start stop : Nat) (para : Nat := 1) : Place := ⟨⟨para⟩, ⟨start, stop⟩⟩

/-- The keys of the obligations of the kind `REF` of the document of the tests. -/
def refs : List Key := [⟨⟨1⟩, .ref, 21⟩, ⟨⟨2⟩, .ref, 0⟩]

/-- The sheet of the author of the worked example. -/
def sheet : Intent :=
  { thesis := some { gloss := "Something existed before each other thing.", place := place 28 33 }
    claims :=
      [{ id := some "c1", gloss := "Each event has a cause.", place := some (place 0 5) },
       { id := some "c2", gloss := "One thing caused each event.", place := some (place 7 14),
         supportedBy := ["c1"] },
       { gloss := "A cause is before its effect." }]
    referents := [(⟨⟨1⟩, .ref, 21⟩, place 16 17)]
    opponents := [{ id := "hume", paras := [⟨2⟩] }]
    terms := [("first cause", "the thing that caused each event")] }

/-- The check, the place and the message of each finding of a sheet. -/
def found (subject : Intent) : List (String × Option (Nat × Nat × Nat) × String) :=
  (subject.validate blocks refs).map fun finding =>
    (finding.check,
     finding.place.map (fun at_ => (at_.para.number, at_.span.start, at_.span.stop)),
     finding.message)

/-! ## A sheet with no fault -/

#guard sheet.validate blocks refs = []
-- Each part is optional: a sheet with no part has no fault.
#guard ({} : Intent).validate blocks refs = []
#guard ({ thesis := some { gloss := "A thesis." } } : Intent).validate blocks refs = []
-- A finding of a sheet is an error, and it rests on the layer of no reader.
#guard ({ sheet with claims := sheet.claims ++ sheet.claims } : Intent).validate blocks refs |>.all
  fun finding => finding.severity == .error && finding.readers.isEmpty

/-! ## An id names one thing -/

#guard found { sheet with claims := sheet.claims ++ [{ id := some "c1", gloss := "Again." }] } =
  [("READ-INTENT-ID", none,
    "The id \"c1\" names 2 claims of the intent sheet. An id names one claim.")]
#guard found { sheet with opponents := sheet.opponents ++ [{ id := "hume", paras := [⟨1⟩] }] } =
  [("READ-INTENT-ID", none,
    "The id \"hume\" names 2 opponents of the intent sheet. An id names one opponent.")]
-- Two claims with no id are two claims.
#guard found { sheet with claims := [{ gloss := "One." }, { gloss := "Two." }] } = []
-- A claim and an opponent can have the same id: they are different kinds of things.
#guard found { sheet with opponents := [{ id := "c1", paras := [⟨2⟩] }] } = []

/-! ## Names that name nothing -/

-- A claim is supported by claims of the sheet, and not by the claim itself. The finding
-- points at the words of the claim.
#guard found { sheet with
    claims := [{ id := some "c2", gloss := "One thing caused each event.",
                 place := some (place 7 14), supportedBy := ["c9", "c2"] }] } =
  [("READ-INTENT-RESOLVE", some (1, 7, 14),
    "The claim \"c2\" has the support \"c9\", and the intent sheet has no claim \"c9\"."),
   ("READ-INTENT-RESOLVE", some (1, 7, 14),
    "The claim \"c2\" has the support \"c2\": a claim does not support the claim itself.")]
-- A claim with no id is named by its number in the sheet.
#guard found { sheet with claims := [{ gloss := "One.", supportedBy := ["c9"] }] } =
  [("READ-INTENT-RESOLVE", none,
    "The claim 1 has the support \"c9\", and the intent sheet has no claim \"c9\".")]
-- The paragraphs of an opponent are paragraphs of the document.
#guard found { sheet with opponents := [{ id := "hume", paras := [⟨2⟩, ⟨7⟩] }] } =
  [("READ-INTENT-RESOLVE", none,
    "The opponent \"hume\" has the paragraph p07, and the document has no such paragraph.")]
-- A referent is for an obligation of the kind `REF` that the document has. The finding points
-- at the word, if the document has it.
#guard found { sheet with referents := [(⟨⟨1⟩, .ref, 9⟩, place 0 2), (⟨⟨5⟩, .ref, 0⟩, place 0 2)] } =
  [("READ-INTENT-RESOLVE", some (1, 9, 10),
    "The intent sheet has a referent for O:p01:REF:9, and the document has no such " ++
    "obligation."),
   ("READ-INTENT-RESOLVE", none,
    "The intent sheet has a referent for O:p05:REF:0, and the document has no such " ++
    "obligation.")]

/-! ## Words that the document does not have -/

#guard found { sheet with
    thesis := some { gloss := "A thesis.", place := place 30 40 }
    claims := [{ id := some "c1", gloss := "One.", place := some (place 3 3) },
               { gloss := "Two.", place := some (place 0 2 9) }]
    referents := [(⟨⟨1⟩, .ref, 21⟩, place 2 5 2)] } =
  [("READ-INTENT-SPAN", none,
    "The thesis has the words [30, 40) of p01, and the paragraph has 34 words."),
   ("READ-INTENT-SPAN", none, "The claim \"c1\" has the span [3, 3), which has no word."),
   ("READ-INTENT-SPAN", none,
    "The claim 2 has the words [0, 2) of p09, and the document has no such paragraph."),
   ("READ-INTENT-SPAN", none,
    "The referent for O:p01:REF:21 has the words [2, 5) of p02, and the paragraph has 3 words.")]

-- The evidence names the thing, and the repair says what to do.
#guard ((({ sheet with claims := [{ id := some "c1", gloss := "One.", place := some (place 3 3) }] }
    : Intent).validate blocks refs).map fun finding => (finding.evidence, finding.repairs)) =
  [([("claim", .text "c1"), ("para", .text "p01"), ("start", .count 3), ("stop", .count 3)],
    ["Call words for the numbers of the words of the paragraph, and correct the span."])]

/-! ## The paragraphs whose words a sheet names -/

-- The sheet names words of the first paragraph only: the paragraph of an opponent has no
-- words in the sheet.
#guard sheet.namedParas = [⟨1⟩]
#guard ({ sheet with claims := [{ gloss := "One.", place := some (place 0 2 2) }] }
  : Intent).namedParas = [⟨1⟩, ⟨2⟩]
#guard ({ referents := [(⟨⟨3⟩, .ref, 4⟩, place 0 2)] } : Intent).namedParas = [⟨1⟩, ⟨3⟩]
#guard ({} : Intent).namedParas = []

-- The record of a sheet has the stamp of each of these paragraphs.
#guard (sheet.stamped fun para => if para.number == 1 then some "aa" else none) =
  { intent := sheet, stamps := [(⟨1⟩, "aa")] }

/-! ## A stored sheet and the text that it names -/

/-- A sheet that names words of three paragraphs, and an opponent in two paragraphs. -/
def wide : Intent :=
  { thesis := some { gloss := "A thesis.", place := place 0 2 3 }
    claims := [{ id := some "c1", gloss := "One.", place := some (place 0 5), supportedBy := ["c2"] },
               { id := some "c2", gloss := "Two.", place := some (place 0 2 2) },
               { gloss := "Three." }]
    referents := [(⟨⟨1⟩, .ref, 21⟩, place 16 17), (⟨⟨1⟩, .ref, 30⟩, place 0 1 2),
                  (⟨⟨2⟩, .ref, 0⟩, place 28 33)]
    opponents := [{ id := "hume", paras := [⟨2⟩, ⟨4⟩] }, { id := "kant", paras := [⟨4⟩] }]
    terms := [("mind", "a note")] }

-- A thesis and a claim keep their gloss and lose a place in a stale paragraph. A referent goes
-- if its word or its antecedent is in a stale paragraph. The ids and the supports stay.
#guard wide.without [⟨2⟩] [] =
  { wide with
    claims := [{ id := some "c1", gloss := "One.", place := some (place 0 5), supportedBy := ["c2"] },
               { id := some "c2", gloss := "Two." }, { gloss := "Three." }]
    referents := [(⟨⟨1⟩, .ref, 21⟩, place 16 17)] }
#guard (wide.without [⟨3⟩] []).thesis = some { gloss := "A thesis." }
-- An opponent loses a paragraph that the document does not have, and an opponent with no
-- paragraph goes.
#guard (wide.without [] [⟨4⟩]).opponents = [{ id := "hume", paras := [⟨2⟩] }]
#guard wide.without [] [] = wide

/-- The stamp of each paragraph of a document of the paragraphs 1 to 3. -/
def stampOf (para : ParaId) : Option String :=
  if para.number ≤ 3 then some s!"sha{para.number}" else none

-- The part of a stored sheet that is current for a document: a paragraph with another stamp,
-- and a paragraph that the document does not have, are stale for the sheet.
#guard (wide.stamped stampOf).current stampOf = (wide.without [] [⟨4⟩], [⟨4⟩])
#guard ({ intent := wide, stamps := [(⟨1⟩, "sha1"), (⟨2⟩, "other"), (⟨3⟩, "sha3")] }
    : StoredIntent).current stampOf = (wide.without [⟨2⟩] [⟨4⟩], [⟨2⟩, ⟨4⟩])
-- A paragraph of an opponent has no stamp: the sheet names no word of it, so another text of
-- the paragraph changes nothing.
#guard ((({ opponents := [{ id := "hume", paras := [⟨2⟩] }] } : Intent).stamped stampOf).current
    fun para => (stampOf para).map (· ++ "x")) =
  ({ opponents := [{ id := "hume", paras := [⟨2⟩] }] }, [])
-- A paragraph with no stamp in the record is stale.
#guard (({ intent := wide, stamps := [] } : StoredIntent).current stampOf).2 =
  [⟨1⟩, ⟨2⟩, ⟨3⟩, ⟨4⟩]

/-! ## The numbers of a sheet -/

#guard sheet.sizeText = "a thesis, 3 claims, 1 referent, 1 opponent, 1 term"
#guard ({} : Intent).sizeText = "no thesis, 0 claims, 0 referents, 0 opponents, 0 terms"

/-! ## The kernel evaluates the checks -/

example : (sheet.validate blocks refs).length = 0 := by decide +kernel
example : (({ sheet with opponents := [{ id := "hume", paras := [⟨7⟩] }] } : Intent).validate
    blocks refs).map (·.check) = ["READ-INTENT-RESOLVE"] := by decide +kernel
example : sheet.namedParas = [⟨1⟩] := by decide +kernel
example : ((wide.stamped stampOf).current stampOf).2 = [⟨4⟩] := by decide +kernel

end BarocoTest.Read.Intent
