import Baroco.Style.Pack

/-!
# Tests for the style rules that read the units of a reading
-/

namespace BarocoTest.Style.Units

open Baroco
open Baroco.Source
open Baroco.Read
open Baroco.Report
open Baroco.Style

/-- A document from a text, with no lexicon entry. -/
def docOf (text : String) : Doc := Doc.of (segment text.toList) { classes := [] }

/-- A paragraph of five sentences of two words: the sentence with the number `n` has the
words `3 * n` to `3 * n + 2`. -/
def five : String := "A b. C d. E f. G h. I j."

/-- A unit of the author in the root context: the sentence with the number `sentence` of a
paragraph of the tests, with a force and with the propositions that it expresses. -/
def unit (id : String) (sentence : Nat) (force : Force := .assert) (props : List String := [])
    (para : Nat := 1) : TextUnit :=
  { id, place := ⟨⟨para⟩, ⟨3 * sentence, 3 * sentence + 3⟩⟩, force, holder := .author
    ctx := .root, props }

/-- A step with a scheme. -/
def step (id : String) (prems : List String) (concl : String)
    (scheme : Option Arg.Scheme := none) : Arg.Step :=
  { id, prems, concl, mode := .defeasible, marker := none, ctx := .root, scheme }

/-- A reading of the reader `b1` with some units and a map. -/
def reading (units : List TextUnit) (map : Arg.ArgMap := {}) : Reading :=
  { reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text, .words] }
    units, map }

/-- The paragraph, the words and the reaction of each hit of a detector in a view. -/
def places (detect : Doc → List Hit) (view : Doc) :
    List (String × Nat × Nat × Option Style.Severity) :=
  (detect view).map fun hit => (hit.para.toString, hit.span.start, hit.span.stop, hit.severity)

/-! ## The order of the units -/

-- The units of a reading are in the order of the paragraphs of the document, and in a
-- paragraph in the order of their first words.
#guard (unitsInOrder (docOf (five ++ "\n\n" ++ five))
    (reading [unit "u4" 1 .assert [] 2, unit "u3" 4, unit "u2" 0 .assert [] 2, unit "u1" 2])).map
    (·.id) = ["u1", "u3", "u2", "u4"]
-- A unit of a paragraph that the document does not have is not read.
#guard (unitsInOrder (docOf five) (reading [unit "u1" 0, unit "u2" 0 .assert [] 2])).map (·.id) =
  ["u1"]

/-! ## STY-C03: point restated -/

/-- A document of three paragraphs. The second one has five sentences. -/
def body : Doc := docOf ("A b.\n\n" ++ five ++ "\n\nA b.")

/-- A reading of the document of three paragraphs: the unit of the first paragraph and the
unit of the last one assert the proposition `P1`, and the unit of each sentence of the
second paragraph has the propositions that `props` gives for its number. -/
def said (props : Nat → List String) (force : Nat → Force := fun _ => .assert) : Reading :=
  reading ([unit "u0" 0 .assert ["P1"]] ++
    (List.range 5).map (fun n => unit s!"u{n + 1}" n (force n) (props n) 2) ++
    [unit "u6" 0 .assert ["P1"] 3])

-- Five units of the second paragraph assert one proposition: the hits are the units after
-- the third one. The units of the first paragraph and of the last one do not count.
#guard (restated (body.readBy (said fun _ => ["P1"]))).map
    (fun hit => (hit.para.toString, hit.span.start, hit.span.stop, hit.why)) =
  [("p02", 9, 12,
    "more than 3 units assert the proposition P1 outside the first paragraph and the last " ++
    "paragraph"),
   ("p02", 12, 15,
    "more than 3 units assert the proposition P1 outside the first paragraph and the last " ++
    "paragraph")]
-- Three such units are no hit, and the fourth one is.
#guard restated (body.readBy (said fun n => if n < 3 then ["P1"] else ["P2"])) = []
#guard places restated (body.readBy (said fun n => if n < 4 then ["P1"] else ["P2"])) =
  [("p02", 9, 12, none)]
-- A unit with another force does not count.
#guard restated (body.readBy (said (fun _ => ["P1"])
    fun n => if n == 0 || n == 4 then .recall else .assert)) = []
-- A unit that asserts two such propositions is two hits.
#guard places restated (body.readBy (said fun n => if n < 3 then ["P1", "P2"] else ["P2", "P1"])) =
  [("p02", 9, 12, none), ("p02", 12, 15, none), ("p02", 9, 12, none), ("p02", 12, 15, none)]
-- A heading is no paragraph: the first paragraph is the block after it, and a unit of the
-- heading counts.
#guard places restated ((docOf ("# A b\n\n" ++ five ++ "\n\nA b.\n\nC d.")).readBy
    (reading ((List.range 5).map fun n => unit s!"u{n}" n .assert ["P1"] 2))) = []
#guard places restated ((docOf ("# A b\n\nA b.\n\n" ++ five ++ "\n\nC d.")).readBy
    (reading ((List.range 5).map fun n => unit s!"u{n}" n .assert ["P1"] 3))) =
  [("p03", 9, 12, none), ("p03", 12, 15, none)]
-- A document of two paragraphs has no unit outside the first one and the last one, and a
-- document with no reading has no hit.
#guard restated ((docOf (five ++ "\n\n" ++ five)).readBy
    (reading ((List.range 5).map fun n => unit s!"u{n}" n .assert ["P1"]))) = []
#guard restated body = []

/-! ## STY-C04: signposting at every level -/

/-- A reading of one paragraph of five sentences, with the force of each unit. -/
def forced (forces : List Force) : Reading :=
  reading (forces.zipIdx.map fun (force, n) => unit s!"u{n}" n force)

-- Each unit about the text is a hit. A paragraph that says what the text does later and
-- brings back what the text said is a hit with a reaction of its own, at the words from the
-- first of these units to the last one.
#guard (signposts ((docOf five).readBy (forced [.metatext, .promise, .assert, .recall, .metatext]))).map
    (fun hit => (hit.span.start, hit.span.stop, hit.severity, hit.why)) =
  [(0, 3, none, "a unit about the text"), (12, 15, none, "a unit about the text"),
   (3, 12, some .warn,
    "the paragraph says what the text does later, and it brings back what the text said")]
-- A paragraph with one of the two is no hit.
#guard signposts ((docOf five).readBy (forced [.promise, .promise, .assert, .assert, .assert])) = []
#guard signposts ((docOf five).readBy (forced [.assert, .recall, .assert, .assert, .recall])) = []
-- A preview in one paragraph and a recap in another one are no hit.
#guard signposts ((docOf (five ++ "\n\n" ++ five)).readBy
    (reading [unit "u1" 0 .promise, unit "u2" 0 .recall [] 2])) = []
-- The recap can be before the preview.
#guard places signposts ((docOf five).readBy (forced [.assert, .recall, .assert, .assert, .promise])) =
  [("p01", 3, 15, some .warn)]
#guard signposts (docOf five) = []

/-! ## STY-C05: concession dismissed -/

/-- A reading of one paragraph: the first unit grants the proposition `P1`, the second unit
asserts the proposition `P2`, and the third unit asserts the proposition `P3`. -/
def granting (map : Arg.ArgMap) (first : TextUnit := unit "u1" 0 .concede ["P1"])
    (second : TextUnit := unit "u2" 1 .assert ["P2"]) : Reading :=
  reading [first, second, unit "u3" 2 .assert ["P3"]] map

/-- A map with some steps and some attacks. -/
def mapOf (steps : List Arg.Step) (attacks : List Arg.Attack := []) : Arg.ArgMap :=
  { steps, attacks }

/-- An attack of a step on a step. -/
def attack (src tgt : String) : Arg.Attack := { id := s!"{src}-{tgt}", src, tgt, how := .undercut }

-- The text grants a point and then asserts something, and the one step of the map is about
-- another thing: the hit is the unit that grants the point.
#guard (dismissed ((docOf five).readBy (granting (mapOf [step "s1" ["P3"] "P4"])))).map
    (fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(0, 3, "the text grants the point and then asserts something, and no step of the map replies")]
-- A step with the point as a premise replies.
#guard dismissed ((docOf five).readBy (granting (mapOf [step "s1" ["P1", "P3"] "P4"]))) = []
-- A step that attacks a step in which the point takes part replies: the point is a premise
-- or the conclusion of the attacked step.
#guard dismissed ((docOf five).readBy (granting
    (mapOf [step "s1" ["P1"] "P5", step "s2" ["P3"] "P4"] [attack "s2" "s1"]))) = []
#guard dismissed ((docOf five).readBy (granting
    (mapOf [step "s1" ["P5"] "P1", step "s2" ["P3"] "P4"] [attack "s2" "s1"]))) = []
-- A step for the point is no reply, and an attack on another step is no reply.
#guard places dismissed ((docOf five).readBy (granting (mapOf [step "s1" ["P5"] "P1"]))) =
  [("p01", 0, 3, none)]
#guard places dismissed ((docOf five).readBy (granting
    (mapOf [step "s1" ["P5"] "P6", step "s2" ["P3"] "P4"] [attack "s2" "s1"]))) =
  [("p01", 0, 3, none)]
-- A step in which the assertion takes part replies: the assertion is its conclusion or one
-- of its premises.
#guard dismissed ((docOf five).readBy (granting (mapOf [step "s1" ["P3"] "P2"]))) = []
#guard dismissed ((docOf five).readBy (granting (mapOf [step "s1" ["P2"] "P4"]))) = []
-- A map with no step says nothing about a reply, and so does a unit with no proposition.
#guard dismissed ((docOf five).readBy (granting {})) = []
#guard dismissed ((docOf five).readBy (granting (mapOf [step "s1" ["P3"] "P4"])
    (unit "u1" 0 .concede))) = []
#guard dismissed ((docOf five).readBy (granting (mapOf [step "s1" ["P3"] "P4"])
    (unit "u1" 0 .concede ["P1"]) (unit "u2" 1 .assert))) = []
-- The next unit is no assertion of the author, or another holder grants the point: no hit.
#guard dismissed ((docOf five).readBy (granting (mapOf [step "s1" ["P3"] "P4"])
    (unit "u1" 0 .concede ["P1"]) (unit "u2" 1 .question ["P2"]))) = []
#guard dismissed ((docOf five).readBy (granting (mapOf [step "s1" ["P3"] "P4"])
    (unit "u1" 0 .concede ["P1"]) { unit "u2" 1 .assert ["P2"] with holder := .named "smith" })) = []
#guard dismissed ((docOf five).readBy (granting (mapOf [step "s1" ["P3"] "P4"])
    { unit "u1" 0 .concede ["P1"] with holder := .named "smith" })) = []
-- The next unit can be the first unit of the next paragraph.
#guard places dismissed ((docOf (five ++ "\n\n" ++ five)).readBy
    (reading [unit "u1" 4 .concede ["P1"], unit "u2" 0 .assert ["P2"] 2]
      (mapOf [step "s1" ["P3"] "P4"]))) = [("p01", 12, 15, none)]
#guard dismissed (docOf five) = []

/-! ## STY-C06: stacked analogies -/

/-- A map in which the propositions `A1`, `A2`, `A3` and `A4` are premises of steps with the
scheme `analogy`, and the proposition `E1` is a premise of a step with the scheme
`example`. -/
def likened : Arg.ArgMap :=
  mapOf [step "s1" ["A1"] "P0" (some .analogy), step "s2" ["A2", "A3", "A4"] "P0" (some .analogy),
         step "s3" ["E1"] "P0" (some .example)]

/-- A reading of one paragraph of five sentences: the first unit asserts a proposition, and
each other unit gives an example with the proposition that `props` names for it. -/
def comparing (props : List String) : Reading :=
  reading (unit "u0" 0 .assert ["P0"] :: props.zipIdx.map fun (prop, n) =>
    unit s!"u{n + 1}" (n + 1) .exemplify [prop]) likened

-- Three analogies in a row are a hit, from the first one to the last one. Four in a row
-- are one hit.
#guard (stackedAnalogies ((docOf five).readBy (comparing ["A1", "A2", "A3"]))).map
    (fun hit => (hit.span.start, hit.span.stop, hit.why)) =
  [(3, 12, "3 analogies or more in a row")]
#guard places stackedAnalogies ((docOf five).readBy (comparing ["A1", "A2", "A3", "A4"])) =
  [("p01", 3, 15, none)]
-- Two analogies are no hit. An example that is no analogy ends a row.
#guard stackedAnalogies ((docOf five).readBy (comparing ["A1", "A2"])) = []
#guard stackedAnalogies ((docOf five).readBy (comparing ["A1", "A2", "E1", "A3"])) = []
#guard stackedAnalogies ((docOf five).readBy (comparing ["E1", "E1", "E1", "E1"])) = []
-- A unit with another force is no analogy, also if it expresses a premise of such a step.
#guard stackedAnalogies ((docOf five).readBy (reading
    ((List.range 5).map fun n => unit s!"u{n}" n .assert ["A1"]) likened)) = []
-- The analogies of a row are in one paragraph.
#guard stackedAnalogies ((docOf (five ++ "\n\n" ++ five)).readBy (reading
    [unit "u1" 3 .exemplify ["A1"], unit "u2" 4 .exemplify ["A2"],
     unit "u3" 0 .exemplify ["A3"] 2] likened)) = []
#guard stackedAnalogies (docOf five) = []

/-! ## A word in an asserted unit -/

/-- A lexicon with a class of vague likelihood words. -/
def hedging : Lexicon := { classes := [("likelihood-vague", ["may", "might"])] }

/-- A document with three members of the class, at the words 1, 8 and 11. -/
def weather : Doc :=
  Doc.of (segment "It may rain. Smith says that it might snow. Might it hail?".toList) hedging

/-- A unit of the document of the weather. -/
def spoken (id : String) (start stop : Nat) (force : Force := .assert)
    (holder : Holder := .author) : TextUnit :=
  { id, place := ⟨⟨1⟩, ⟨start, stop⟩⟩, force, holder, ctx := .root }

/-- The first word of each hit of the class in a view, for the hits in an asserted unit. -/
def hedges (view : Doc) : List Nat :=
  (asserted (lexical "likelihood-vague") view).map (·.span.start)

-- The unit of a word is the shortest unit of the reading that has the word.
#guard ((unitAt (reading [spoken "u1" 4 11, spoken "u2" 6 10 .report (.named "smith")])
    ⟨⟨1⟩, ⟨8, 9⟩⟩).map (·.id)) = some "u2"
#guard ((unitAt (reading [spoken "u1" 4 11, spoken "u2" 6 10]) ⟨⟨1⟩, ⟨5, 6⟩⟩).map (·.id)) = some "u1"
#guard (unitAt (reading [spoken "u1" 4 11]) ⟨⟨1⟩, ⟨11, 12⟩⟩).isNone
#guard (unitAt (reading [spoken "u1" 4 11]) ⟨⟨2⟩, ⟨5, 6⟩⟩).isNone
-- A document with no reading keeps each hit.
#guard hedges weather = [1, 8, 11]
-- For a reader, a hit stays if the unit of its first word is an assertion of the author.
-- The words of a view that the text reports and the words of a question are no hits.
#guard hedges (weather.readBy (reading [spoken "u1" 0 4, spoken "u2" 4 11 .report (.named "smith"),
    spoken "u3" 11 15 .question])) = [1]
-- The unit of the word is the innermost one: the author asserts that Smith says something,
-- and the words of Smith are a unit of their own.
#guard hedges (weather.readBy (reading [spoken "u1" 0 4, spoken "u2" 4 11,
    spoken "u3" 6 10 .report (.named "smith"), spoken "u4" 11 15 .question])) = [1]
#guard hedges (weather.readBy (reading [spoken "u1" 0 4, spoken "u2" 4 11, spoken "u4" 11 15 .question])) =
  [1, 8]
-- An assertion of another holder is no assertion of the author.
#guard hedges (weather.readBy (reading [spoken "u1" 0 4 .assert (.named "smith")])) = [8, 11]
-- A hit at a word of no unit stays: the reading says nothing about the word.
#guard hedges (weather.readBy (reading [spoken "u2" 4 11 .report (.named "smith")])) = [1, 11]

/-! ## The rules -/

/-- What the tests read of a finding: its check, its first word, its severity and its
readers. -/
def shown (finding : Finding) : String × Nat × Report.Severity × List String :=
  (finding.check, (finding.place.map (·.span.start)).getD 0, finding.severity, finding.readers)

-- Each rule needs a reading, and each of its findings is a warning that rests on the reading.
#guard [Pack.styC03, Pack.styC04, Pack.styC05, Pack.styC06].all fun rule =>
  rule.needs == [.words, .reading] && rule.severity == .warn && rule.refines.isEmpty
#guard (findings [Pack.styC03] body [said fun _ => ["P1"]]).map shown =
  [("STY-C03", 9, .warn, ["b1"]), ("STY-C03", 12, .warn, ["b1"])]
#guard (findings [Pack.styC05] (docOf five) [granting (mapOf [step "s1" ["P3"] "P4"])]).map shown =
  [("STY-C05", 0, .warn, ["b1"])]
#guard (findings [Pack.styC06] (docOf five) [comparing ["A1", "A2", "A3"]]).map shown =
  [("STY-C06", 3, .warn, ["b1"])]
-- The budget of the rule of the signposts permits one unit about the text for each 250
-- words: the first such unit of a short text is no finding. The budget does not count the
-- paragraph with a preview and a recap.
#guard (findings [Pack.styC04] (docOf five)
    [forced [.metatext, .promise, .metatext, .recall, .metatext]]).map shown =
  [("STY-C04", 3, .warn, ["b1"]), ("STY-C04", 6, .warn, ["b1"]), ("STY-C04", 12, .warn, ["b1"])]
#guard ((findings [Pack.styC04] (docOf five)
    [forced [.metatext, .assert, .metatext, .assert, .assert]]).map (·.message)) =
  ["Signposting at every level (a unit about the text). This is hit 2 of 2; the budget is 1 " ++
   "for each 250 words."]
#guard findings [Pack.styC03, Pack.styC04, Pack.styC05, Pack.styC06] body = []
-- A reading refines the two rules of the estimative words, and this build reads it. A finding
-- of such a rule is a finding of the words: it names no reader.
#guard [Pack.styE01, Pack.styE04].all fun rule =>
  rule.needs == [.words] && rule.refines == [.reading] && rule.readsReading
#guard (findings [Pack.styE01] weather).map shown =
  [("STY-E01", 1, .warn, []), ("STY-E01", 8, .warn, []), ("STY-E01", 11, .warn, [])]
#guard (findings [Pack.styE01] weather [reading [spoken "u1" 0 4,
    spoken "u2" 4 11 .report (.named "smith"), spoken "u3" 11 15 .question]]).map shown =
  [("STY-E01", 1, .warn, [])]

/-! ## The kernel evaluates the rules -/

example : places restated (body.readBy (said fun _ => ["P1"])) =
    [("p02", 9, 12, none), ("p02", 12, 15, none)] := by
  decide +kernel
example : places signposts ((docOf five).readBy (forced [.assert, .recall, .assert, .assert, .promise])) =
    [("p01", 3, 15, some .warn)] := by
  decide +kernel
example : places dismissed ((docOf five).readBy (granting (mapOf [step "s1" ["P3"] "P4"]))) =
    [("p01", 0, 3, none)] := by
  decide +kernel
example : places stackedAnalogies ((docOf five).readBy (comparing ["A1", "A2", "A3"])) =
    [("p01", 3, 12, none)] := by
  decide +kernel
example : hedges (weather.readBy (reading [spoken "u1" 0 4, spoken "u2" 4 11 .report (.named "smith"),
    spoken "u3" 11 15 .question])) = [1] := by
  decide +kernel

end BarocoTest.Style.Units
