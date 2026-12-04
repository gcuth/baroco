import Baroco.Command.Check
import Baroco.Wire.Cli

/-!
# Tests for the subcommand `check`

The golden tests in `fixtures/golden/check` compare whole responses. These
tests look at single fields.
-/

namespace BarocoTest.Command.Check

open Lean (Json)
open Baroco
open Baroco.Source

/-- The text of the document of the tests: the first use of a term in each paragraph, and a
pronoun in the second one. -/
def text : String := "The machine works.\n\nIt has a device."

/-- The lexicon of the tests: two technical terms, and a pronoun that raises a reference. -/
def lexicon : Json :=
  (Json.parse <|
    "{\"base\": {\"schema\": \"baroco/0.1\", \"cls\": {}, " ++
    "\"register\": {\"machine\": \"technical\", \"device\": \"technical\"}, " ++
    "\"trigger\": {\"REF\": {\"it\": {}}}}}").toOption.getD .null

/-- A unit that the author asserts in the root context. -/
def unit (id : String) (para start stop : Nat) : Read.TextUnit :=
  { id, place := ⟨⟨para⟩, ⟨start, stop⟩⟩, force := .assert, holder := .author, ctx := .root }

/-- A reading of the document: a unit for each sentence, and the two terms as background.
With `pronoun`, the reading answers the reference of the second paragraph. -/
def reading (pronoun : Bool) : Read.Reading :=
  { reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text] }
    units := [unit "u1" 1 0 3, unit "u2" 2 0 4]
    answers := [(⟨⟨1⟩, .term, 1⟩, .given .background), (⟨⟨2⟩, .term, 3⟩, .given .background)] ++
               (if pronoun then [(⟨⟨2⟩, .ref, 0⟩, .given (.reference .generic))] else []) }

/-- The document of a profile with the background terms `background`. -/
def profile (background : List String := []) : Json :=
  Json.mkObj [("schema", "baroco/0.1"), ("name", "sceptic"),
              ("background", Json.arr (background.map fun (term : String) => (term : Json)).toArray),
              ("accepts", Json.arr #["defined", "argued"])]

/-- The readings of a request: the reading of the reader `b1` in the form of the store. -/
def readings (subject : Read.Reading) : Json :=
  Json.mkObj
    [("b1", Wire.storedJson (Read.stamp (Wire.stampOf (segment text.toList)) subject))]

/-- The response to a request for the checks of tier T3 on a reading, with the fields
`more`. -/
def ask (pronoun : Bool := true) (more : List (String × Json) := []) : Json :=
  let parts := layout text.toList
  let common : List (String × Json) :=
    [("schema", "baroco/0.1"), ("source", text), ("lexicon", lexicon),
     ("blocks", Wire.encodeBlocks text.toList parts (Wire.lastId parts)),
     ("readings", readings (reading pronoun)),
     ("reader", "b1"), ("tiers", Json.arr #["T3"]), ("profile", profile)]
  let request := Json.mkObj (common.filter (fun (name, _) => !more.any (·.1 == name)) ++ more)
  (Json.parse (Wire.respond Command.check request.compress).stdout).toOption.getD .null

/-- A field of a response, as compact JSON. -/
def field (response : Json) (name : String) : Option String :=
  (response.getObjVal? name).toOption.map (·.compress)

/-- The checks and the paragraphs of the findings of a response. -/
def found (response : Json) : List (String × String) :=
  ((response.getObjVal? "findings" >>= (·.getArr?)).toOption.getD #[]).toList.filterMap
    fun item =>
      match item.getObjValAs? String "check", item.getObjValAs? String "para" with
      | .ok check, .ok para => some (check, para)
      | _, _ => none

/-- The lines of the text of a response. -/
def lines (response : Json) : List String :=
  ((response.getObjValAs? String "text").toOption.getD "").splitOn "\n"

/-- The code of a rejection. -/
def code (response : Json) : Option String :=
  (response.getObjVal? "error" >>= (·.getObjValAs? String "code")).toOption

/-! ## The findings of the tier -/

#guard (field ask "reader", field ask "profile", field ask "tiers") =
  (some "\"b1\"", some "\"sceptic\"", some "[\"T3\"]")
#guard field ask "checks" =
  some (Json.arr (State.checks.map fun (name : String) => (name : Json)).toArray).compress
#guard field ask "scope" = some "[\"p01\",\"p02\"]"
-- Each finding is new, so the response has its record for the findings log.
#guard found ask = [("READ-TERM-UNDEF", "p01"), ("READ-TERM-UNDEF", "p02")]
#guard (field ask "findings_total", field ask "blocked") = (some "2", some "[]")
#guard (((ask).getObjVal? "append" >>= (·.getArr?)).toOption.getD #[]).size = 2
#guard (lines ask).take 4 =
  ["Checks of tier T3 on the reading of b1, for the profile sceptic.",
   "The reading has units or answers for each paragraph.",
   s!"Checks: {", ".intercalate State.checks}.",
   "Found: 2 findings."]
-- A reader of the profile who knows a term needs no definition of it.
#guard found (ask true [("profile", profile ["machine"])]) = [("READ-TERM-UNDEF", "p02")]
#guard found (ask true [("profile", profile ["machine", "device"])]) = []
-- The response then has the note of the background probe: the terms that the text needs.
#guard ((lines (ask true [("profile", profile ["machine", "device"])])).drop 3).take 2 =
  ["Found: 1 finding.",
   "F-0001 READ-BACKGROUND note: The text needs these background terms of the profile " ++
     "sceptic: \"machine\" and \"device\". A reader who does not know such a term has a " ++
     "finding at its first use. Readers: b1."]

/-! ## The labels of the steps -/

/-- The reading with a map: a step from an example to a general claim, with a question of
the reader and, with `objection`, a position that attacks it. -/
def argued (objection : Bool) (more : List Arg.Step := []) : Read.Reading :=
  { reading true with
    map := { props := ["E", "C", "N"].map fun id => { id, gloss := id }
             steps := [{ id := "s1", prems := ["E"], concl := "C", mode := .defeasible
                         marker := none, ctx := .root, scheme := some .example
                         slots := [("E", .case)], raised := [3] }] ++ more
             attacks := if objection then
               [{ id := "a1", src := "s2", tgt := "s1", how := .rebut }] else [] } }

/-- A position with no premise. -/
def position : Arg.Step :=
  { id := "s2", prems := [], concl := "N", mode := .defeasible, marker := none, ctx := .root }

-- A reading with no map has no step, and the text has no line for the steps.
#guard field ask "steps" = some "[]"
#guard !(lines ask).any (·.startsWith "Steps:")
-- The response has the label of each step under the attacks of the map, and its label with
-- the critical questions that the reader raises. The line of the text names each step that
-- is not in.
#guard field (ask true [("readings", readings (argued true [position]))]) "steps" =
  some ("[{\"id\":\"s1\",\"label\":\"out\",\"with_questions\":\"out\"}," ++
        "{\"id\":\"s2\",\"label\":\"in\",\"with_questions\":\"in\"}]")
#guard ((lines (ask true [("readings", readings (argued true [position]))])).drop 2).take 1 =
  ["Steps: 2. Under the attacks of the map: s1 out; each other step is in. With the critical " ++
   "questions that the reader raises: the same labels."]
#guard ((lines (ask true [("readings", readings (argued false [position]))])).drop 2).take 1 =
  ["Steps: 2. Under the attacks of the map: each step is in. With the critical questions " ++
   "that the reader raises: s1 out; each other step is in."]
#guard ((lines (ask true [("readings", readings (argued false))])).drop 2).take 1 =
  ["Steps: 1. Under the attacks of the map: each step is in. With the critical questions " ++
   "that the reader raises: s1 out."]
-- The checks of the support of the steps are checks of the tier.
#guard (((((ask true [("readings", readings (argued false))]).getObjVal? "findings" >>=
    (·.getArr?)).toOption.getD #[]).toList.filterMap fun item =>
      (item.getObjValAs? String "check").toOption).filter (·.startsWith "ARG-")) =
  ["ARG-CQ", "ARG-THIN", "ARG-BARE"]

/-! ## A paragraph with an open obligation -/

-- The tier gives no finding at the words of the paragraph, and the response names it.
#guard found (ask false) = [("READ-TERM-UNDEF", "p01")]
#guard field (ask false) "blocked" = some "[{\"open\":1,\"para\":\"p02\"}]"
#guard (lines (ask false)).contains
  "Not checked: p02 (1 open obligation). Give each answer with reading_put, and call check again."

/-! ## The verdicts of the steps: tier T4 -/

/-- The reading with a step that the text presents as necessary, from the first sentence to
the second one, and with the forms `premise` and `conclusion` of its two propositions. -/
def formal (premise conclusion : String) : Read.Reading :=
  let implicit : List Read.LexEntry := [⟨"Device", none⟩, ⟨"Works", none⟩]
  { reading true with
    units := [{ unit "u1" 1 0 3 with props := ["P"] }, { unit "u2" 2 0 4 with props := ["C"] }]
    map := { props := ["P", "C"].map fun id => { id, gloss := id }
             steps := [{ id := "s1", prems := ["P"], concl := "C", mode := .deductive
                         marker := none, ctx := .root }] }
    forms := { sig := { preds := [⟨"Device", 1, "{0} is a device"⟩, ⟨"Works", 1, "{0} works"⟩] }
               props := [{ prop := "C", text := some conclusion, lex := implicit
                           liberties := [.tenseDropped, .other "the machine is each thing"] },
                         { prop := "P", text := some premise, lex := implicit }] } }

/-- The response to a request for the checks of the tiers `tiers` on the reading with the
forms `premise` and `conclusion`, with the runs of proof files `proofs`. -/
def judge (premise conclusion : String) (tiers : List String := ["T4"])
    (proofs : List (String × Json) := []) : Json :=
  ask true [("readings", readings (formal premise conclusion)),
            ("tiers", Json.arr (tiers.map fun (tier : String) => (tier : Json)).toArray),
            ("proofs", Json.mkObj proofs)]

/-- The ids of the proof files that a response asks for. -/
def awaited (response : Json) : List String :=
  ((response.getObjVal? "prove" >>= (·.getArr?)).toOption.getD #[]).toList.filterMap fun item =>
    (item.getObjValAs? String "id").toOption

/-- The record of a run that Lean accepted. -/
def accepted : Json :=
  Json.mkObj [("elaborated", true), ("stopped", false),
              ("axioms", Json.arr #["propext", "Classical.choice", "Quot.sound"])]

/-- A conclusion that says less than the premise `all x. Works(x)`: the truth table shows the
step. -/
def weaker : String := "(all x. Works(x)) | (all x. Device(x))"

/-- A step that needs a proof: each thing works, so one thing works. -/
def needsProof : Json := judge "all x. Works(x)" "ex x. Works(x)"

/-- The response for the reading with a step that needs a proof, with the field `steps` of
the request. -/
def limited (steps : Json) (tiers : List String := ["T4"]) : Json :=
  ask true [("readings", readings (formal "all x. Works(x)" "ex x. Works(x)")),
            ("tiers", Json.arr (tiers.map fun (tier : String) => (tier : Json)).toArray),
            ("steps", steps)]

-- The field `steps` of a request names the steps whose proof files the response asks for.
-- With the step of the reading, the response asks for its file, and it says so.
#guard awaited (limited (Json.arr #["s1"])) = awaited needsProof
#guard (lines (limited (Json.arr #["s1"]))).contains
  "Proof files of the step s1 with no run: 1. The response asks for these files only."
-- With no step, the response asks for no file, and the verdicts are the same.
#guard awaited (limited (Json.arr #[])) = [] && (awaited needsProof).length = 1
#guard field (limited (Json.arr #[])) "steps" = field needsProof "steps"
#guard (lines (limited (Json.arr #[]))).contains
  "Proof files of no step with no run: 0. The response asks for these files only."
-- A request with no such field asks for each file, and has no such line.
#guard !(lines needsProof).any (·.startsWith "Proof files of")
-- A step that the reading does not have, or that the text does not present as necessary.
#guard field (limited (Json.arr #["s9"])) "error" =
  some ("{\"code\":\"unknown-step\",\"message\":\"The reading of the reader \\\"b1\\\" has no " ++
        "step \\\"s9\\\" that the text presents as necessary. Such steps are: s1.\"}")
-- The field is for tier T4: a response of tier T3 only reads its form and no more.
#guard (field (limited (Json.arr #["s9"]) ["T3"]) "error").isNone
#guard ((field (limited (Json.arr #["the step"])) "error").map
    fun text => (text.splitOn "bad-request").length) = some 2
#guard ((field (limited "s1") "error").map fun text => (text.splitOn "bad-request").length) =
  some 2

-- A step that is not valid has a countermodel. The record of the step has its verdict, the
-- certificate, the consistency of its premises and the liberties of its forms.
#guard field (judge "all x. Works(x)" "all x. Device(x)") "steps" =
  some ("[{\"certificate\":\"model\",\"consistency\":\"consistent\",\"id\":\"s1\"," ++
        "\"label\":\"out\",\"liberties\":[\"tense-dropped\",{\"other\":\"the machine is " ++
        "each thing\"}],\"verdict\":\"invalid\",\"with_questions\":\"out\"}]")
-- The labels of tier T3 read the verdicts too: a step that is not valid is out, in a
-- response of tier T3 only.
#guard field (judge "all x. Works(x)" "all x. Device(x)" ["T3"]) "steps" =
  some "[{\"id\":\"s1\",\"label\":\"out\",\"with_questions\":\"out\"}]"
#guard (field (judge "all x. Works(x)" "all x. Device(x)") "tiers",
        field (judge "all x. Works(x)" "all x. Device(x)") "prove") =
  (some "[\"T4\"]", some "[]")
#guard field (judge "all x. Works(x)" "all x. Device(x)") "checks" =
  some (Json.arr (Validity.checks.map fun (name : String) => (name : Json)).toArray).compress
#guard ((lines (judge "all x. Works(x)" "all x. Device(x)")).take 5 ++
    ((lines (judge "all x. Works(x)" "all x. Device(x)")).drop 8).take 1) =
  ["Checks of tier T4 on the reading of b1, for the profile sceptic.",
   "The reading has units or answers for each paragraph.",
   "Steps: 1. Under the attacks of the map: s1 out. With the critical questions that the " ++
     "reader raises: the same labels. A step that is not valid is out: s1.",
   "Verdicts: s1 invalid (countermodel with 1 thing).",
   "Commitments of the author: 2 with a form; consistent (model with 1 thing).",
   s!"Checks: {", ".intercalate Validity.checks}."]
-- The response has what the tier knows of the commitments of the author.
#guard field (judge "all x. Works(x)" "all x. Device(x)") "commitments" =
  some "{\"consistency\":\"consistent\",\"denied\":[],\"props\":[\"P\",\"C\"]}"
-- Commitments that the truth table refutes: the finding is one of tier T3, and a response
-- of tier T4 only has the line and the record.
#guard field (judge "all x. Works(x)" "~(all x. Works(x))") "commitments" =
  some ("{\"by\":\"table\",\"consistency\":\"inconsistent\",\"denied\":[]," ++
        "\"props\":[\"P\",\"C\"]}")
#guard (lines (judge "all x. Works(x)" "~(all x. Works(x))")).contains
  "Commitments of the author: 2 with a form; inconsistent (truth table)."
#guard (found (judge "all x. Works(x)" "~(all x. Works(x))" ["T3"])).contains
  ("READ-COMMIT-CLASH", "p02")
#guard !(found (judge "all x. Works(x)" "~(all x. Works(x))")).contains
  ("READ-COMMIT-CLASH", "p02")
-- The response has each form in words, with the units of its proposition and their text:
-- what a reader needs for a review of the forms.
#guard field (judge "all x. Works(x)" "all x. Device(x)") "renderings" =
  some ("[{\"prop\":\"P\",\"reviews\":[],\"say\":\"for each thing x: x works\",\"units\":[{\"id\":\"u1\"," ++
        "\"para\":\"p01\",\"quote\":\"The machine works\",\"span\":[0,3]}]}," ++
        "{\"prop\":\"C\",\"reviews\":[],\"say\":\"for each thing x: x is a device\",\"units\":[{\"id\":" ++
        "\"u2\",\"para\":\"p02\",\"quote\":\"It has a device\",\"span\":[0,4]}]}]")
#guard ((lines (judge "all x. Works(x)" "all x. Device(x)")).drop 5).take 3 =
  ["Forms in words: 2.",
   "- P, p01 [0, 3) \"The machine works\": for each thing x: x works.",
   "- C, p02 [0, 4) \"It has a device\": for each thing x: x is a device."]
#guard (field (judge "all x. Works(x)" "all x. Device(x)" ["T3"]) "renderings").isNone
-- A response of tier T3 only has no record of the commitments.
#guard (field (judge "all x. Works(x)" "all x. Device(x)" ["T3"]) "commitments").isNone
-- A conclusion that repeats its premise: the step is valid, and it has a finding.
#guard found (judge "all x. Works(x)" "all x. Works(x)") = [("LOG-CIRCULAR", "p02")]
#guard field (judge "all x. Works(x)" "all x. Works(x)") "steps" =
  some ("[{\"certificate\":\"table\",\"consistency\":\"consistent\",\"id\":\"s1\"," ++
        "\"idle\":[],\"label\":\"in\",\"liberties\":[\"tense-dropped\",{\"other\":\"the " ++
        "machine is each thing\"}],\"verdict\":\"valid\",\"with_questions\":\"in\"}]")
-- A step that the truth table shows.
#guard (lines (judge "all x. Works(x)" weaker)).contains
  "Verdicts: s1 valid (truth table)."
-- Only the tiers of the request give findings: tier T3 has findings for this reading, and
-- tier T4 has none for a step with a verdict.
#guard field (judge "all x. Works(x)" weaker) "findings_total" = some "0"
#guard (field (judge "all x. Works(x)" weaker ["T4", "T3"]) "tiers",
        field (judge "all x. Works(x)" weaker ["T3"]) "findings_total" ==
          field (judge "all x. Works(x)" weaker ["T3", "T4"]) "findings_total") =
  (some "[\"T3\",\"T4\"]", true)
#guard (lines (judge "all x. Works(x)" weaker ["T3", "T4"])).take 1 =
  ["Checks of the tiers T3 and T4 on the reading of b1, for the profile sceptic."]
#guard field (judge "all x. Works(x)" weaker ["T3", "T4"]) "checks" =
  some (Json.arr ((State.checks ++ Validity.checks).map fun (name : String) =>
    (name : Json)).toArray).compress
-- A response of tier T3 only has no verdict and no proof file.
#guard (field (judge "all x. Works(x)" weaker ["T3"]) "prove").isNone
#guard field (judge "all x. Works(x)" weaker ["T3"]) "steps" =
  some "[{\"id\":\"s1\",\"label\":\"in\",\"with_questions\":\"in\"}]"
-- A step that needs a proof has no verdict without a run of its proof file: the response
-- has the file, and a finding.
#guard (awaited needsProof).length = 1 && (awaited needsProof).all Wire.isSha256
#guard (((needsProof.getObjVal? "prove" >>= (·.getArr?)).toOption.getD #[]).toList.filterMap
    fun item => (item.getObjValAs? String "source").toOption).map
      (fun source => (Wire.proofId source, (source.splitOn "theorem step : Entails").length)) =
  (awaited needsProof).map (·, 2)
#guard ((lines needsProof).drop 3).take 3 =
  ["Verdicts: s1 unknown (proof not run).",
   "Commitments of the author: 2 with a form; consistent (model with 1 thing).",
   "Proof files with no run: 1."]
#guard found needsProof = [("LOG-UNKNOWN", "p02")]
-- With the run of the file, the step is valid, and the response asks for no file.
#guard (lines (judge "all x. Works(x)" "ex x. Works(x)" ["T4"]
    ((awaited needsProof).map (·, accepted)))).contains
  "Verdicts: s1 valid (proof that Lean checked)."
#guard field (judge "all x. Works(x)" "ex x. Works(x)" ["T4"]
    ((awaited needsProof).map (·, accepted))) "prove" = some "[]"
-- The run of another file changes nothing.
#guard awaited (judge "all x. Works(x)" "ex x. Works(x)" ["T4"]
    [(Wire.proofId "another file", accepted)]) = awaited needsProof
-- A reading with no form has no verdict for its step.
#guard (lines (ask true [("readings", readings { formal "true" "true" with forms := {} }),
                         ("tiers", Json.arr #["T4"])])).contains
  "Verdicts: s1 unknown (no form)."
-- A reading with no step that the text presents as necessary.
#guard (lines (ask true [("readings", readings (argued false)), ("tiers", Json.arr #["T4"])])).contains
  "Verdicts: no step of the map has the mode deductive."

/-! ## Rejections -/

#guard code (ask true [("tiers", Json.arr #["T5"])]) = some "bad-request"
#guard code (judge "true" "true" ["T4"] [("abc", accepted)]) = some "bad-request"
#guard code (judge "true" "true" ["T4"] [(Wire.proofId "a", Json.mkObj [("elaborated", true)])]) =
  some "bad-request"
#guard code (judge "true" "true" ["T4"] [(Wire.proofId "a", accepted)]) = none
#guard code (ask true [("tiers", Json.arr #[])]) = some "bad-request"
#guard code (ask true [("tiers", Json.arr #["T3", "T3"])]) = some "bad-request"
#guard code (ask true [("reader", "b2")]) = some "unknown-reader"
#guard code (ask true [("profile", "sceptic")]) = some "bad-request"

end BarocoTest.Command.Check
