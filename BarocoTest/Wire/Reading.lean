import Baroco.Wire.Reading

/-!
# Tests for `Baroco.Wire.Reading`
-/

namespace BarocoTest.Wire.Reading

open Lean (Json)
open Baroco
open Baroco.Source
open Baroco.Oblig
open Baroco.Read
open Baroco.Wire

/-- Two results of a decoder are equal if they are the same value or the same message. -/
instance {ε α : Type} [BEq ε] [BEq α] : BEq (Except ε α) where
  beq
    | .ok first, .ok second => first == second
    | .error first, .error second => first == second
    | _, _ => false

/-- The reading in the object that a text holds, or the message of the rejection. -/
def decode (text : String) : Except String Reading :=
  match Json.parse text with
  | .error message => .error message
  | .ok json =>
    match (Cursor.top json).object readingFields >>= Fields.reading with
    | .ok reading => .ok reading
    | .error rejection => .error s!"{rejection.code}: {rejection.message}"

/-- The compact text of the JSON form of a reading. -/
def encode (reading : Reading) : String := (Json.mkObj (readingJson reading)).compress

/-- The compact text of a JSON text. -/
def compact (text : String) : String := ((Json.parse text).toOption.getD .null).compress

/-- The record of a blind reader, as JSON text. -/
def b1 : String :=
  "{\"id\": \"b1\", \"role\": \"blind\", \"independence\": \"fresh\", \"saw\": [\"text\", \"words\"]}"

/-- A place of the first paragraph, as JSON text. -/
def at_ (start stop : Nat) : String := s!"\{\"para\": \"p01\", \"span\": [{start}, {stop}]}"

/-- A unit of the first paragraph that the author asserts, as JSON text. -/
def unit (id : String) (start stop : Nat) : String :=
  s!"\{\"id\": \"{id}\", \"para\": \"p01\", \"span\": [{start}, {stop}], \"force\": \"assert\", " ++
  "\"holder\": \"author\", \"ctx\": \"root\"}"

/-- The reading of the worked example of the specification, appendix C, by the reader `b1`:
the layers L3 and L4. -/
def worked : String :=
  "{\"reader\": " ++ b1 ++ ", " ++
  "\"chains\": [{\"id\": \"e1\", \"label\": \"the first cause\", \"kind\": \"abstract\", " ++
  s!"\"mentions\": [{at_ 16 17}, {at_ 21 22}]}], " ++
  s!"\"units\": [{unit "u1" 0 5}, {unit "u2" 7 14}, {unit "u3" 15 26}, {unit "u4" 28 33}], " ++
  "\"answers\": {" ++
  "\"O:p01:CONN:6\": {\"type\": \"inference\", \"from\": [\"u1\"], \"to\": \"u2\", " ++
  "\"mode\": \"deductive\"}, " ++
  s!"\"O:p01:CONN:15\": \{\"type\": \"condition\", \"from\": [{at_ 16 20}], \"to\": {at_ 21 26}}, " ++
  s!"\"O:p01:REF:21\": \{\"type\": \"bound\", \"ante\": {at_ 16 17}}, " ++
  "\"O:p01:CONN:27\": {\"type\": \"inference\", \"from\": [\"u2\", \"u3\"], \"to\": \"u4\", " ++
  "\"mode\": \"deductive\"}}, " ++
  "\"gist\": {\"thesis\": \"u4\", \"supports\": [\"u1\", \"u3\"], \"unargued\": [\"u1\", \"u3\"]}}"

/-- A place of the first paragraph. -/
def place (start stop : Nat) : Place := ⟨⟨1⟩, ⟨start, stop⟩⟩

/-- A unit of the first paragraph that the author asserts. -/
def asserted (id : String) (start stop : Nat) : TextUnit :=
  { id, place := place start stop, force := .assert, holder := .author, ctx := .root }

/-- The reading of the worked example, as a value. -/
def reading : Reading :=
  { reader := { id := "b1", role := .blind, independence := .fresh, saw := [.text, .words] }
    chains := [{ id := "e1", label := "the first cause", kind := .abstract,
                 mentions := [place 16 17, place 21 22] }]
    units := [asserted "u1" 0 5, asserted "u2" 7 14, asserted "u3" 15 26, asserted "u4" 28 33]
    answers :=
      [(⟨⟨1⟩, .conn, 6⟩, .given (.inference ["u1"] "u2" .deductive)),
       (⟨⟨1⟩, .conn, 15⟩,
        .given (.relation .condition [.words (place 16 20)] (.words (place 21 26)))),
       (⟨⟨1⟩, .ref, 21⟩, .given (.reference (.bound (place 16 17)))),
       (⟨⟨1⟩, .conn, 27⟩, .given (.inference ["u2", "u3"] "u4" .deductive))]
    gist := some { thesis := some "u4", supports := ["u1", "u3"], unargued := ["u1", "u3"] } }

/-! ## The reading of the worked example -/

-- The decoder gives the reading, with the answers in the order of the obligations.
#guard decode worked == .ok reading
-- The encoder gives the same JSON, and the reading is the same after a round trip.
#guard encode reading = compact worked
#guard decode (encode reading) == .ok reading

-- A reading has the record of its reader. Each section can be absent, and `null` is absent.
#guard (decode ("{\"reader\": " ++ b1 ++ "}")).toOption.map (·.ids) = some []
#guard (decode ("{\"reader\": " ++ b1 ++ ", \"units\": null, \"gist\": null}")).toOption.map
    (fun found => (found.units.length, found.gist.isSome)) = some (0, false)
-- A reading with no gist has no field for it.
#guard encode { reading with gist := none, chains := [], units := [], answers := [] } =
  compact ("{\"reader\": " ++ b1 ++ ", \"chains\": [], \"units\": [], \"answers\": {}}")
#guard decode "{}" == .error "bad-request: The request has no field \"reader\"."

/-! ## Units -/

/-- The first unit of a reading with the units `units`, or the message of the rejection. -/
def units (text : String) : Except String (List TextUnit) :=
  (decode ("{\"reader\": " ++ b1 ++ ", \"units\": [" ++ text ++ "]}")).map (·.units)

/-- A unit with the force, the holder, the context and the fields `more`. -/
def unitOf (force holder ctx : String) (more : String := "") : String :=
  s!"\{\"id\": \"u1\", \"para\": \"p02\", \"span\": [3, 9], \"force\": \"{force}\", " ++
  s!"\"holder\": \"{holder}\", \"ctx\": \"{ctx}\"{more}}"

#guard units (unitOf "suppose" "hypothetical" "u0") ==
  .ok [{ id := "u1", place := ⟨⟨2⟩, ⟨3, 9⟩⟩, force := .suppose, holder := .hypothetical,
         ctx := .within "u0" }]
-- A unit that reports a view has the endorsement of the author, and its holder can be the
-- citation key of a source.
#guard (units (unitOf "report" "smith:2020.a" "root" ", \"endorse\": \"no\"")).map
    (·.map fun item => (item.holder, item.endorse)) == .ok [(.named "smith:2020.a", some .no)]
#guard units (unitOf "report" "common" "root") ==
  .error ("bad-request: The unit at \"units[0]\" has the force \"report\", so it must have " ++
          "the field \"endorse\": \"yes\", \"no\", \"neutral\" or \"unclear\".")
#guard units (unitOf "assert" "author" "root" ", \"endorse\": \"yes\"") ==
  .error ("bad-request: The field \"units[0].endorse\" is for a unit with the force " ++
          "\"report\" only.")
-- Each value is from its closed list.
#guard units (unitOf "claim" "author" "root") ==
  .error ("bad-request: The field \"units[0].force\" must be \"assert\", \"suppose\", " ++
          "\"define\", \"stipulate\", \"question\", \"direct\", \"promise\", \"recall\", " ++
          "\"concede\", \"deny\", \"report\", \"exemplify\", \"quote\", \"meta\" or \"aside\".")
#guard units (unitOf "assert" "the author" "root") ==
  .error ("bad-request: The field \"units[0].holder\" must be \"author\", \"reader\", " ++
          "\"hypothetical\" or \"common\", or the id of an opponent or the citation key of a " ++
          "source, such as \"smith2020\".")
#guard units (unitOf "assert" "author" "the root") ==
  .error ("bad-request: The field \"units[0].ctx\" must be \"root\", or the id of the unit " ++
          "that opened the context.")
-- The id of a unit is an id, and the words `root` and `outside` are none.
#guard ["u1", "U-1_a", "x"].all isId && ["", "1u", "u 1", "u.1", "root", "outside", "ü1"].all (!isId ·)
#guard units ((unitOf "assert" "author" "root").replace "\"u1\"" "\"root\"") ==
  .error ("bad-request: The field \"units[0].id\" must be an id: a letter, and then " ++
          "letters, digits, hyphens and underscores, such as \"u1\". The words \"root\" and " ++
          "\"outside\" are no ids.")
#guard units ((unitOf "assert" "author" "root").replace "[3, 9]" "[3]") ==
  .error ("bad-request: The field \"units[0].span\" must be a span: a list of two whole " ++
          "numbers, such as [0, 5].")
#guard units ((unitOf "assert" "author" "root").replace "\"p02\"" "\"2\"") ==
  .error "bad-request: The field \"units[0].para\" must be a paragraph id such as \"p01\"."
#guard (units ((unitOf "assert" "author" "root").replace "\"ctx\"" "\"context\"")).toOption.isNone

/-! ## The argument map -/

/-- The map of the worked example, as JSON text. The first proposition has no kind, and the
third step is not signalled in the text. -/
def mapText : String :=
  "{\"props\": {\"P1\": {\"gloss\": \" Each event has some cause. \"}, " ++
  "\"C1\": {\"gloss\": \"One thing caused each event.\", \"kind\": \"claim\"}, " ++
  "\"D1\": {\"gloss\": \"An event is a change.\", \"kind\": \"definition\"}}, " ++
  "\"steps\": [{\"id\": \"s1\", \"prems\": [\"P1\"], \"concl\": \"C1\", \"mode\": \"deductive\", " ++
  "\"marker\": \"O:p01:CONN:6\", \"ctx\": \"root\"}, " ++
  "{\"id\": \"s2\", \"prems\": [], \"concl\": \"P1\", \"mode\": \"defeasible\", " ++
  "\"marker\": null, \"ctx\": \"u2\"}], " ++
  "\"attacks\": [{\"id\": \"a1\", \"src\": \"s2\", \"tgt\": \"s1\", \"how\": \"undermine\", " ++
  "\"on\": \"P1\"}, {\"id\": \"a2\", \"src\": \"s1\", \"tgt\": \"s2\", \"how\": \"rebut\"}], " ++
  "\"thesis\": \"C1\"}"

/-- The map of a reading with the reader `b1` and the map with the JSON text `text`. -/
def mapOf (text : String) : Except String Arg.ArgMap :=
  (decode ("{\"reader\": " ++ b1 ++ ", \"map\": " ++ text ++ "}")).map (·.map)

/-- That map, as a value. The propositions are in the order of their ids. -/
def argMap : Arg.ArgMap :=
  { props := [{ id := "C1", gloss := "One thing caused each event." },
              { id := "D1", gloss := "An event is a change.", kind := .definition },
              { id := "P1", gloss := "Each event has some cause." }]
    steps := [{ id := "s1", prems := ["P1"], concl := "C1", mode := .deductive
                marker := some ⟨⟨1⟩, .conn, 6⟩, ctx := .root },
              { id := "s2", prems := [], concl := "P1", mode := .defeasible, marker := none
                ctx := .within "u2" }]
    attacks := [{ id := "a1", src := "s2", tgt := "s1", how := .undermine, on := some "P1" },
                { id := "a2", src := "s1", tgt := "s2", how := .rebut }]
    thesis := some "C1" }

-- The decoder gives the map. A proposition with no kind is a claim, and a gloss has no space
-- at its two ends.
#guard mapOf mapText == .ok argMap
-- The record has the kind of each proposition, and the marker `null` of a step that the text
-- does not signal. The map is the same after a round trip.
#guard (decode (encode { reader := reading.reader, map := argMap })).map (·.map) == .ok argMap
#guard encode
    { reader := reading.reader
      map :=
        { props := [{ id := "P1", gloss := "x" }]
          steps := [{ id := "s1", prems := ["P1"], concl := "P1", mode := .deductive
                      marker := none, ctx := .root }] } } =
  compact ("{\"reader\": " ++ b1 ++ ", \"chains\": [], \"units\": [], \"answers\": {}, " ++
    "\"map\": {\"props\": {\"P1\": {\"gloss\": \"x\", \"kind\": \"claim\"}}, " ++
    "\"steps\": [{\"id\": \"s1\", \"prems\": [\"P1\"], \"concl\": \"P1\", " ++
    "\"mode\": \"deductive\", \"marker\": null, \"ctx\": \"root\"}], \"attacks\": []}}")
-- Each section of a map can be absent, and a reading with an empty map has no field for it.
#guard mapOf "{}" == .ok {} && mapOf "{\"thesis\": \"C2\"}" == .ok { thesis := some "C2" }
#guard (decode ("{\"reader\": " ++ b1 ++ ", \"map\": null}")).map (·.map.isEmpty) == .ok true
-- A step says if the text signals it: the field `marker` is necessary, and it is the id of
-- an obligation of the kind `CONN`, or `null`.
#guard mapOf ("{\"steps\": [{\"id\": \"s1\", \"prems\": [], \"concl\": \"P1\", " ++
    "\"mode\": \"deductive\", \"ctx\": \"root\"}]}") ==
  .error "bad-request: The value at \"map.steps[0]\" has no field \"marker\"."
#guard mapOf ("{\"steps\": [{\"id\": \"s1\", \"prems\": [], \"concl\": \"P1\", " ++
    "\"mode\": \"deductive\", \"marker\": \"O:p01:REF:21\", \"ctx\": \"root\"}]}") ==
  .error ("bad-request: The field \"map.steps[0].marker\" must be the id of an obligation of " ++
          "the kind CONN, such as \"O:p01:CONN:6\", or null.")
#guard (mapOf ("{\"steps\": [{\"id\": \"s1\", \"prems\": [], \"concl\": \"P1\", " ++
    "\"mode\": \"certain\", \"marker\": null, \"ctx\": \"root\"}]}")).toOption.isNone
#guard (mapOf ("{\"steps\": [{\"id\": \"s1\", \"prems\": \"P1\", \"concl\": \"P1\", " ++
    "\"mode\": \"deductive\", \"marker\": null, \"ctx\": \"root\"}]}")).toOption.isNone
-- A step can have a scheme, and the slot of the scheme that each premise fills. A step with
-- no scheme has no field for it, and so has a step with no slot.
#guard (mapOf ("{\"steps\": [{\"id\": \"s1\", \"prems\": [\"P2\", \"P1\"], \"concl\": \"C1\", " ++
    "\"mode\": \"defeasible\", \"marker\": null, \"ctx\": \"root\", \"scheme\": \"expert\", " ++
    "\"slots\": {\"P2\": \"said\", \"P1\": \"expert\"}}]}")).map
    (fun map => map.steps.map fun step => (step.scheme, step.slots)) ==
  .ok [(some .expert, [("P1", .expert), ("P2", .said)])]
#guard (mapOf ("{\"steps\": [{\"id\": \"s1\", \"prems\": [], \"concl\": \"C1\", " ++
    "\"mode\": \"defeasible\", \"marker\": null, \"ctx\": \"root\", \"scheme\": null, " ++
    "\"slots\": null}]}")).map (fun map => map.steps.map fun step => (step.scheme, step.slots)) ==
  .ok [(none, [])]
#guard encode
    { reader := reading.reader
      map :=
        { steps := [{ id := "s1", prems := ["P1"], concl := "C1", mode := .defeasible
                      marker := none, ctx := .root, scheme := some .trackRecord
                      slots := [("P1", .pastWork)] }] } } =
  compact ("{\"reader\": " ++ b1 ++ ", \"chains\": [], \"units\": [], \"answers\": {}, " ++
    "\"map\": {\"props\": {}, " ++
    "\"steps\": [{\"id\": \"s1\", \"prems\": [\"P1\"], \"concl\": \"C1\", " ++
    "\"mode\": \"defeasible\", \"marker\": null, \"ctx\": \"root\", " ++
    "\"scheme\": \"track-record\", \"slots\": {\"P1\": \"past-work\"}}], \"attacks\": []}}")
-- A step can raise critical questions of its scheme, each by its number. A step that raises
-- no question has no field for them.
#guard (mapOf ("{\"steps\": [{\"id\": \"s1\", \"prems\": [\"P1\"], \"concl\": \"C1\", " ++
    "\"mode\": \"defeasible\", \"marker\": null, \"ctx\": \"root\", \"scheme\": \"expert\", " ++
    "\"raised\": [2, 5]}]}")).map (fun map => map.steps.map (·.raised)) == .ok [[2, 5]]
#guard (mapOf ("{\"steps\": [{\"id\": \"s1\", \"prems\": [\"P1\"], \"concl\": \"C1\", " ++
    "\"mode\": \"defeasible\", \"marker\": null, \"ctx\": \"root\", \"raised\": null}]}")).map
    (fun map => map.steps.map (·.raised)) == .ok [[]]
#guard encode
    { reader := reading.reader
      map :=
        { steps := [{ id := "s1", prems := ["P1"], concl := "C1", mode := .defeasible
                      marker := none, ctx := .root, scheme := some .expert, raised := [2, 5] }] } } =
  compact ("{\"reader\": " ++ b1 ++ ", \"chains\": [], \"units\": [], \"answers\": {}, " ++
    "\"map\": {\"props\": {}, " ++
    "\"steps\": [{\"id\": \"s1\", \"prems\": [\"P1\"], \"concl\": \"C1\", " ++
    "\"mode\": \"defeasible\", \"marker\": null, \"ctx\": \"root\", " ++
    "\"scheme\": \"expert\", \"raised\": [2, 5]}], \"attacks\": []}}")
-- The number of a critical question is a whole number, and the first question has the
-- number 1.
#guard mapOf ("{\"steps\": [{\"id\": \"s1\", \"prems\": [\"P1\"], \"concl\": \"C1\", " ++
    "\"mode\": \"defeasible\", \"marker\": null, \"ctx\": \"root\", \"raised\": [1, 0]}]}") ==
  .error ("bad-request: The field \"map.steps[0].raised[1]\" must be the number of a critical " ++
          "question: the first question has the number 1.")
#guard (mapOf ("{\"steps\": [{\"id\": \"s1\", \"prems\": [\"P1\"], \"concl\": \"C1\", " ++
    "\"mode\": \"defeasible\", \"marker\": null, \"ctx\": \"root\", \"raised\": [\"2\"]}]}")).toOption.isNone
#guard (mapOf ("{\"steps\": [{\"id\": \"s1\", \"prems\": [\"P1\"], \"concl\": \"C1\", " ++
    "\"mode\": \"defeasible\", \"marker\": null, \"ctx\": \"root\", \"raised\": 2}]}")).toOption.isNone
-- The scheme and each slot are words of closed lists, and a slot is for the id of a
-- proposition.
#guard mapOf ("{\"steps\": [{\"id\": \"s1\", \"prems\": [], \"concl\": \"C1\", " ++
    "\"mode\": \"defeasible\", \"marker\": null, \"ctx\": \"root\", \"scheme\": \"induction\"}]}") ==
  .error ("bad-request: The field \"map.steps[0].scheme\" must be \"deduction\", " ++
          "\"definition\", \"example\", \"practical\", \"abduction\", \"track-record\", " ++
          "\"expert\", \"cause\", \"analogy\", \"requirement\", \"counterexample\", " ++
          "\"perception\", \"testimony\", \"sign\" or \"rule\".")
#guard (mapOf ("{\"steps\": [{\"id\": \"s1\", \"prems\": [\"P1\"], \"concl\": \"C1\", " ++
    "\"mode\": \"defeasible\", \"marker\": null, \"ctx\": \"root\", " ++
    "\"slots\": {\"P1\": \"reason\"}}]}")).toOption.isNone
#guard mapOf ("{\"steps\": [{\"id\": \"s1\", \"prems\": [\"P1\"], \"concl\": \"C1\", " ++
    "\"mode\": \"defeasible\", \"marker\": null, \"ctx\": \"root\", " ++
    "\"slots\": {\"1\": \"case\"}}]}") ==
  .error ("bad-request: The field \"map.steps[0].slots\" has the name \"1\", which is not an " ++
          "id: a letter, and then letters, digits, hyphens and underscores, such as \"u1\". " ++
          "The words \"root\" and \"outside\" are no ids.")
-- A proposition has an id and a gloss with a word, and its kind is of the closed list.
#guard mapOf "{\"props\": {\"P 1\": {\"gloss\": \"x\"}}}" ==
  .error ("bad-request: The field \"map.props\" has the name \"P 1\", which is not " ++ idRule ++ ".")
#guard mapOf "{\"props\": {\"P1\": {\"gloss\": \"  \"}}}" ==
  .error ("bad-request: The field \"map.props.P1.gloss\" must say in some words what the " ++
          "proposition says.")
#guard mapOf "{\"props\": {\"P1\": {\"gloss\": \"x\", \"kind\": \"fact\"}}}" ==
  .error ("bad-request: The field \"map.props.P1.kind\" must be \"claim\", \"definition\", " ++
          "\"observation\", \"value\" or \"other\".")
-- An attack has an id, two steps and a way of the closed list.
#guard mapOf "{\"attacks\": [{\"src\": \"s2\", \"tgt\": \"s1\", \"how\": \"rebut\"}]}" ==
  .error "bad-request: The value at \"map.attacks[0]\" has no field \"id\"."
#guard mapOf ("{\"attacks\": [{\"id\": \"a1\", \"src\": \"s2\", \"tgt\": \"s1\", " ++
    "\"how\": \"defeat\"}]}") ==
  .error ("bad-request: The field \"map.attacks[0].how\" must be \"rebut\", \"undercut\" or " ++
          "\"undermine\".")
#guard (mapOf "{\"theses\": []}").toOption.isNone && (mapOf "[]").toOption.isNone
-- A unit names the propositions that it expresses.
#guard (units (unitOf "assert" "author" "root" ", \"props\": [\"P1\", \"C1\"]")).map
    (·.map (·.props)) == .ok [["P1", "C1"]]
#guard (units (unitOf "assert" "author" "root" ", \"props\": \"P1\"")).toOption.isNone

/-! ## The record of a reader, chains and the gist -/

#guard decode ("{\"reader\": " ++ b1.replace "blind" "critic" ++ "}") ==
  .error ("bad-request: The field \"reader.role\" must be \"syntax\", \"blind\", \"author\", " ++
          "\"formaliser\", \"parser\" or \"human\".")
#guard decode ("{\"reader\": " ++ b1.replace "\"words\"" "\"text\"" ++ "}") ==
  .error "bad-request: The field \"reader.saw[1]\" repeats \"text\"."
#guard decode ("{\"reader\": " ++ b1.replace "\"b1\"" "\"Reader 1\"" ++ "}") ==
  .error ("bad-request: The field \"reader.id\" must be the name of a reader: lower-case " ++
          "letters, digits and hyphens, with a letter first, such as \"b1\", and not the word \"intent\".")
#guard decode ("{\"reader\": " ++ b1 ++ ", \"chains\": [{\"id\": \"e1\", \"label\": \"x\", " ++
    "\"kind\": \"idea\", \"mentions\": []}]}") ==
  .error ("bad-request: The field \"chains[0].kind\" must be \"person\", \"group\", " ++
          "\"object\", \"place\", \"event\", \"abstract\", \"claim\", \"text\" or \"other\".")
-- A reader who can name no thesis says so with `null`.
#guard (decode ("{\"reader\": " ++ b1 ++ ", \"gist\": {\"thesis\": null, \"supports\": [], " ++
    "\"unargued\": [\"u2\"]}}")).map (·.gist) ==
  .ok (some { thesis := none, supports := [], unargued := ["u2"] })
#guard decode ("{\"reader\": " ++ b1 ++ ", \"gist\": {\"supports\": [], \"unargued\": []}}") ==
  .error "bad-request: The value at \"gist\" has no field \"thesis\"."

/-! ## Answers -/

/-- The answer to the obligation with the id `id` in a reading, or the message of the
rejection. -/
def answerTo (id text : String) : Except String Answer :=
  (decode ("{\"reader\": " ++ b1 ++ ", \"answers\": {\"" ++ id ++ "\": " ++ text ++ "}}")).map
    fun found => (found.answers.map (·.2)).headD (.na .quoted)

/-- Each form of answer: the id of an obligation, the JSON text and the answer. -/
def forms : List (String × String × Answer) :=
  [("O:p01:REF:3", "{\"type\": \"chain\", \"chain\": \"e1\"}", .given (.reference (.chain "e1"))),
   ("O:p01:REF:3", "{\"type\": \"chain\", \"chain\": \"e1\", \"cataphoric\": true}",
    .given (.reference (.chain "e1") (cataphoric := true))),
   ("O:p01:REF:3", s!"\{\"type\": \"bound\", \"ante\": {at_ 1 2}}",
    .given (.reference (.bound (place 1 2)))),
   ("O:p01:REF:3", "{\"type\": \"expletive\"}", .given (.reference .expletive)),
   ("O:p01:REF:3", s!"\{\"type\": \"discourse\", \"range\": {at_ 0 9}}",
    .given (.reference (.discourse (place 0 9)))),
   ("O:p01:REF:3", "{\"type\": \"generic\"}", .given (.reference .generic)),
   ("O:p01:CONN:3", "{\"type\": \"inference\", \"from\": [], \"to\": \"u2\", \"mode\": \"defeasible\"}",
    .given (.inference [] "u2" .defeasible)),
   ("O:p01:CONN:3", s!"\{\"type\": \"contrast\", \"from\": [\"u1\", {at_ 4 6}], \"to\": \"u2\"}",
    .given (.relation .contrast [.unit "u1", .words (place 4 6)] (.unit "u2"))),
   ("O:p01:CONN:3", "{\"type\": \"none\"}", .given .unrelated),
   ("O:p01:ATTR:3", s!"\{\"holder\": \"kant1781\", \"extent\": {at_ 3 9}, \"endorse\": \"unclear\"}",
    .given (.attribution (.named "kant1781") (place 3 9) .unclear)),
   ("O:p01:STANCE:3", "{\"support\": [\"u1\", \"u2\"]}", .given (.support ["u1", "u2"])),
   ("O:p01:STANCE:3", "{\"support\": []}", .given (.support [])),
   ("O:p01:QUEST:3", "{\"type\": \"open\", \"answer\": \"u2\"}", .given (.question (some "u2"))),
   ("O:p01:QUEST:3", "{\"type\": \"open\", \"answer\": null}", .given (.question none)),
   ("O:p01:QUEST:3", "{\"type\": \"rhetorical\", \"asserts\": \"u1\"}", .given (.rhetorical "u1")),
   ("O:p01:PROM:3", "{\"gloss\": \"a proof\", \"delivered\": \"u7\"}",
    .given (.promise "a proof" (.unit "u7"))),
   ("O:p01:PROM:3", "{\"gloss\": \"a proof\", \"delivered\": \"outside\"}",
    .given (.promise "a proof" .outside)),
   ("O:p01:PROM:3", "{\"gloss\": \"a proof\", \"delivered\": null}",
    .given (.promise "a proof" .missing)),
   ("O:p01:BACK:3", "{\"target\": \"u1\"}", .given (.pointer (some (.unit "u1")))),
   ("O:p01:BACK:3", s!"\{\"target\": {at_ 0 4}}", .given (.pointer (some (.words (place 0 4))))),
   ("O:p01:BACK:3", "{\"target\": null}", .given (.pointer none)),
   ("O:p01:SCOPE:0", "{\"order\": [0, 3]}", .given (.order [0, 3])),
   ("O:p01:SCOPE:0",
    "{\"order\": [0, 3], \"alts\": [{\"order\": [3, 0], \"status\": \"live\", " ++
      "\"why\": \"the next sentence needs this reading\"}]}",
    .given (.order [0, 3])
      [{ body := .order [3, 0], status := .live, why := "the next sentence needs this reading" }]),
   ("O:p01:MODAL:3", "{\"modality\": \"deontic\"}", .given (.modality .deontic)),
   ("O:p01:MODAL:3", "{\"modality\": \"other\"}", .given (.modality .other)),
   ("O:p01:QUANT:3", "{\"force\": \"all\", \"domain\": \"events\"}",
    .given (.quantity .every "events")),
   ("O:p01:QUANT:3", "{\"force\": \"some\", \"domain\": \"things that cause events\"}",
    .given (.quantity .atLeastOne "things that cause events")),
   ("O:p01:QUANT:3", "{\"force\": \"kind\", \"domain\": \"dinosaurs\"}",
    .given (.quantity .kind "dinosaurs")),
   ("O:p01:NEGC:3", "{\"claim\": \"u2\"}", .given (.denial (some "u2"))),
   ("O:p01:NEGC:3", "{\"claim\": null}", .given (.denial none)),
   ("O:p01:DEF:3", "{\"type\": \"unique\"}", .given (.definite .unique)),
   ("O:p01:DEF:3", s!"\{\"type\": \"bridging\", \"anchor\": {at_ 0 2}}",
    .given (.definite (.bridging (place 0 2)))),
   ("O:p01:DEF:3", "{\"type\": \"familiar\"}", .given (.definite .familiar)),
   ("O:p01:CMP:3", s!"\{\"standard\": {at_ 5 8}}", .given (.compared (.words (place 5 8)))),
   ("O:p01:CMP:3", "{\"standard\": \"the old tool\"}",
    .given (.compared (.gloss "the old tool"))),
   ("O:p01:EX:3", "{\"general\": \"u2\"}", .given (.instanceOf (some "u2"))),
   ("O:p01:EX:3", "{\"general\": null}", .given (.instanceOf none)),
   ("O:p01:QUOTE:3", "{\"source\": \"smith:2020.a\"}", .given (.quoted (some "smith:2020.a"))),
   ("O:p01:QUOTE:3", "{\"source\": null}", .given (.quoted none)),
   ("O:p01:CITE:3", "{\"claim\": \"u2\"}", .given (.cited (some "u2"))),
   ("O:p01:CITE:3", "{\"claim\": null}", .given (.cited none)),
   ("O:p01:RANGE:3", "{\"scale\": \"the size of a firm\"}",
    .given (.range (some "the size of a firm"))),
   ("O:p01:RANGE:3", "{\"scale\": null}", .given (.range none)),
   ("O:p01:TERM:3", "{\"type\": \"defined\", \"unit\": \"u2\"}", .given (.defined "u2")),
   ("O:p01:TERM:3", "{\"type\": \"background\"}", .given .background),
   ("O:p01:TERM:3", "{\"type\": \"sense\", \"sense\": \"sense-2\"}", .given (.sense "sense-2")),
   ("O:p01:TERM:3",
    "{\"type\": \"background\", \"alts\": [{\"type\": \"defined\", \"unit\": \"u2\", " ++
      "\"status\": \"live\"}]}",
    .given .background [{ body := .defined "u2", status := .live }]),
   ("O:p01:REF:3", "{\"na\": \"other-sense\"}", .na .otherSense),
   ("O:p01:CONN:3", "{\"na\": \"quoted\"}", .na .quoted),
   ("O:p01:REF:3",
    "{\"type\": \"chain\", \"chain\": \"e1\", \"alts\": [{\"type\": \"chain\", \"chain\": " ++
    "\"e2\", \"status\": \"live\", \"why\": \"the nearer noun\"}, {\"type\": \"generic\", " ++
    "\"status\": \"remote\"}]}",
    .given (.reference (.chain "e1"))
      [{ body := .reference (.chain "e2"), status := .live, why := "the nearer noun" },
       { body := .reference .generic, status := .remote }])]

-- The decoder reads each form, and the encoder writes the same JSON.
#guard forms.all fun (id, text, expected) => answerTo id text == .ok expected
#guard forms.all fun (id, text, expected) =>
  encode { reading with chains := [], units := [], gist := none
                        answers := (Key.parse id).toList.map (·, expected) } =
  compact ("{\"reader\": " ++ b1 ++ ", \"chains\": [], \"units\": [], \"answers\": {\"" ++ id ++
           "\": " ++ text ++ "}}")

-- The form of an answer is the form of the kind in the id of its obligation.
#guard answerTo "O:p01:CONN:3" "{\"type\": \"chain\", \"chain\": \"e1\"}" ==
  .error ("bad-request: The field \"answers.O:p01:CONN:3.type\" must be \"inference\", " ++
          "\"explanation\", \"condition\", \"concession\", \"contrast\", \"temporal\", " ++
          "\"purpose\", \"elaboration\", \"instance\", \"restatement\", \"alternative\", " ++
          "\"addition\" or \"none\".")
#guard answerTo "O:p01:REF:3" "{\"type\": \"pronoun\"}" ==
  .error ("bad-request: The field \"answers.O:p01:REF:3.type\" must be \"chain\", \"bound\", " ++
          "\"expletive\", \"discourse\" or \"generic\".")
#guard answerTo "O:p01:QUEST:3" "{\"type\": \"real\"}" ==
  .error "bad-request: The field \"answers.O:p01:QUEST:3.type\" must be \"open\" or \"rhetorical\"."
-- The units of a reading answer an obligation of the kind `UNIT`.
#guard answerTo "O:p01:UNIT:0" "{\"units\": [\"u1\"]}" ==
  .error ("bad-request: The field \"answers.O:p01:UNIT:0\" is an answer to an obligation of " ++
          "the kind UNIT. The units of the reading answer such an obligation: give them in " ++
          "the field \"units\".")
#guard answerTo "p01:REF:3" "{\"type\": \"generic\"}" ==
  .error ("bad-request: The field \"answers\" has the name \"p01:REF:3\", which is not the " ++
          "id of an obligation, such as \"O:p01:REF:21\".")

-- An inference has its mode, and its premises are units. Each other relation has one side
-- or more that it starts from. No relation has no side.
#guard answerTo "O:p01:CONN:3" "{\"type\": \"inference\", \"from\": [\"u1\"], \"to\": \"u2\"}" ==
  .error "bad-request: The value at \"answers.O:p01:CONN:3\" has no field \"mode\"."
#guard answerTo "O:p01:CONN:3" (s!"\{\"type\": \"inference\", \"from\": [{at_ 0 2}], " ++
    "\"to\": \"u2\", \"mode\": \"deductive\"}") ==
  .error ("bad-request: The field \"answers.O:p01:CONN:3.from[0]\" must be an id: a letter, " ++
          "and then letters, digits, hyphens and underscores, such as \"u1\". The words " ++
          "\"root\" and \"outside\" are no ids.")
#guard answerTo "O:p01:CONN:3" "{\"type\": \"contrast\", \"from\": [], \"to\": \"u2\"}" ==
  .error "bad-request: The field \"answers.O:p01:CONN:3.from\" must name one unit or place at least."
#guard answerTo "O:p01:CONN:3" "{\"type\": \"none\", \"to\": \"u2\"}" ==
  .error ("bad-request: The value at \"answers.O:p01:CONN:3\" has the unknown field \"to\". " ++
          "Its fields are: \"type\", \"alts\".")
#guard answerTo "O:p01:CONN:3" "{\"type\": \"contrast\", \"from\": [7], \"to\": \"u2\"}" ==
  .error ("bad-request: The field \"answers.O:p01:CONN:3.from[0]\" must be the id of a unit, " ++
          "or a place with the fields \"para\" and \"span\".")

-- An order of scope names two items or more by the numbers of their first words, each one
-- time.
#guard answerTo "O:p01:SCOPE:0" "{\"order\": [3]}" ==
  .error ("bad-request: The field \"answers.O:p01:SCOPE:0.order\" must name two " ++
          "scope-bearing items or more by their first words, each one time.")
#guard answerTo "O:p01:SCOPE:0" "{\"order\": [0, 3, 0]}" ==
  .error ("bad-request: The field \"answers.O:p01:SCOPE:0.order\" must name two " ++
          "scope-bearing items or more by their first words, each one time.")
#guard (answerTo "O:p01:SCOPE:0" "{\"order\": []}").toOption.isNone
#guard (answerTo "O:p01:SCOPE:0" "{\"order\": [0, \"3\"]}").toOption.isNone
#guard (answerTo "O:p01:SCOPE:0" "{\"order\": [0, -3]}").toOption.isNone
#guard answerTo "O:p01:SCOPE:0" "{}" ==
  .error "bad-request: The value at \"answers.O:p01:SCOPE:0\" has no field \"order\"."
#guard answerTo "O:p01:SCOPE:0" "{\"na\": \"other-sense\"}" == .ok (.na .otherSense)
#guard (answerTo "O:p01:SCOPE:0"
    "{\"order\": [0, 3], \"alts\": [{\"order\": [3], \"status\": \"live\"}]}").toOption.isNone

-- The kind of modality and the force of a quantifier are from closed lists, and the domain
-- of a quantifier has a word at least. The spaces at the two ends of a domain are no part
-- of it.
#guard answerTo "O:p01:MODAL:3" "{\"modality\": \"moral\"}" ==
  .error ("bad-request: The field \"answers.O:p01:MODAL:3.modality\" must be \"epistemic\", " ++
          "\"deontic\", \"alethic\", \"ability\" or \"other\".")
#guard answerTo "O:p01:MODAL:3" "{}" ==
  .error "bad-request: The value at \"answers.O:p01:MODAL:3\" has no field \"modality\"."
#guard answerTo "O:p01:QUANT:3" "{\"force\": \"none\", \"domain\": \"events\"}" ==
  .error ("bad-request: The field \"answers.O:p01:QUANT:3.force\" must be \"all\", \"most\", " ++
          "\"typical\", \"some\" or \"kind\".")
#guard answerTo "O:p01:QUANT:3" "{\"force\": \"all\", \"domain\": \"  \"}" ==
  .error ("bad-request: The field \"answers.O:p01:QUANT:3.domain\" must say in some words " ++
          "which things the word speaks of.")
#guard answerTo "O:p01:QUANT:3" "{\"force\": \"all\"}" ==
  .error "bad-request: The value at \"answers.O:p01:QUANT:3\" has no field \"domain\"."
#guard answerTo "O:p01:QUANT:3" "{\"force\": \"all\", \"domain\": \" events \"}" ==
  .ok (.given (.quantity .every "events"))
#guard answerTo "O:p01:MODAL:3" "{\"na\": \"other-sense\"}" == .ok (.na .otherSense)
#guard answerTo "O:p01:QUANT:3" "{\"na\": \"quoted\"}" == .ok (.na .quoted)

-- The answer to a denial names the unit that puts the denied claim forward, or it says with
-- `null` that nobody does.
#guard answerTo "O:p01:NEGC:3" "{}" ==
  .error "bad-request: The value at \"answers.O:p01:NEGC:3\" has no field \"claim\"."
#guard (answerTo "O:p01:NEGC:3" "{\"claim\": \"nobody else\"}").toOption.isNone
#guard (answerTo "O:p01:NEGC:3" "{\"claim\": 2}").toOption.isNone
#guard answerTo "O:p01:NEGC:3" "{\"na\": \"other-sense\"}" == .ok (.na .otherSense)
-- The answer to a definite noun phrase has one of three types, and only a bridge has an
-- anchor.
#guard answerTo "O:p01:DEF:3" "{\"type\": \"known\"}" ==
  .error ("bad-request: The field \"answers.O:p01:DEF:3.type\" must be \"unique\", " ++
          "\"bridging\" or \"familiar\".")
#guard answerTo "O:p01:DEF:3" "{\"type\": \"bridging\"}" ==
  .error "bad-request: The value at \"answers.O:p01:DEF:3\" has no field \"anchor\"."
#guard (answerTo "O:p01:DEF:3" s!"\{\"type\": \"unique\", \"anchor\": {at_ 0 2}}").toOption.isNone
#guard (answerTo "O:p01:DEF:3" "{}").toOption.isNone
#guard answerTo "O:p01:DEF:3" "{\"na\": \"other-sense\"}" == .ok (.na .otherSense)

-- The answer to a comparative gives the standard of the comparison: the place of the words
-- that name it, or some words of the reader.
#guard answerTo "O:p01:CMP:3" "{}" ==
  .error "bad-request: The value at \"answers.O:p01:CMP:3\" has no field \"standard\"."
#guard answerTo "O:p01:CMP:3" "{\"standard\": \"  \"}" ==
  .error ("bad-request: The field \"answers.O:p01:CMP:3.standard\" must say in some words " ++
          "what the comparison is with, or it must be the place of the words that say it.")
#guard answerTo "O:p01:CMP:3" "{\"standard\": \" the old tool \"}" ==
  .ok (.given (.compared (.gloss "the old tool")))
#guard (answerTo "O:p01:CMP:3" "{\"standard\": null}").toOption.isNone
#guard (answerTo "O:p01:CMP:3" "{\"standard\": 2}").toOption.isNone
#guard answerTo "O:p01:CMP:3" "{\"na\": \"other-sense\"}" == .ok (.na .otherSense)

-- The answer to an example names the unit with the general claim, or it says with `null`
-- that no unit of the text has this claim.
#guard answerTo "O:p01:EX:3" "{}" ==
  .error "bad-request: The value at \"answers.O:p01:EX:3\" has no field \"general\"."
#guard (answerTo "O:p01:EX:3" "{\"general\": \"no claim\"}").toOption.isNone
#guard (answerTo "O:p01:EX:3" "{\"general\": \"u2\", \"claim\": \"u2\"}").toOption.isNone
#guard answerTo "O:p01:EX:3" "{\"na\": \"other-sense\"}" == .ok (.na .otherSense)

-- The answer to a quotation names the source by its citation key, or it says with `null`
-- that the text names no source.
#guard answerTo "O:p01:QUOTE:3" "{}" ==
  .error "bad-request: The value at \"answers.O:p01:QUOTE:3\" has no field \"source\"."
#guard answerTo "O:p01:QUOTE:3" "{\"source\": \"Smith (2020)\"}" ==
  .error ("bad-request: The field \"answers.O:p01:QUOTE:3.source\" must be the citation key " ++
          "of a source, such as \"smith2020\", or null.")
#guard (answerTo "O:p01:QUOTE:3" "{\"source\": 2}").toOption.isNone
#guard answerTo "O:p01:QUOTE:3" "{\"na\": \"other-sense\"}" == .ok (.na .otherSense)

-- The answer to a citation names the unit with the claim that the citation supports, or it
-- says with `null` that the citation supports no claim of the text.
#guard answerTo "O:p01:CITE:3" "{}" ==
  .error "bad-request: The value at \"answers.O:p01:CITE:3\" has no field \"claim\"."
#guard (answerTo "O:p01:CITE:3" "{\"claim\": \"the first one\"}").toOption.isNone
#guard answerTo "O:p01:CITE:3" "{\"na\": \"quoted\"}" == .ok (.na .quoted)

-- The answer to a range names the scale that joins its two ends, in some words, or it says
-- with `null` that no scale joins them.
#guard answerTo "O:p01:RANGE:3" "{}" ==
  .error "bad-request: The value at \"answers.O:p01:RANGE:3\" has no field \"scale\"."
#guard answerTo "O:p01:RANGE:3" "{\"scale\": \"  \"}" ==
  .error ("bad-request: The field \"answers.O:p01:RANGE:3.scale\" must say in some words " ++
          "which scale joins the two ends of the range, or it must be null.")
#guard answerTo "O:p01:RANGE:3" "{\"scale\": \" time \"}" == .ok (.given (.range (some "time")))
#guard (answerTo "O:p01:RANGE:3" "{\"scale\": 2}").toOption.isNone
#guard answerTo "O:p01:RANGE:3" "{\"na\": \"other-sense\"}" == .ok (.na .otherSense)

-- The answer to a term has a type: the unit that defines the term, or `background`.
#guard answerTo "O:p01:TERM:3" "{\"type\": \"common\"}" ==
  .error ("bad-request: The field \"answers.O:p01:TERM:3.type\" must be \"defined\", " ++
          "\"background\" or \"sense\".")
-- A sense has an id: lower-case letters, digits and hyphens, with a letter first.
#guard answerTo "O:p01:TERM:3" "{\"type\": \"sense\", \"sense\": \"Sense 2\"}" ==
  .error ("bad-request: The field \"answers.O:p01:TERM:3.sense\" must be the id of a sense: " ++
          "lower-case letters, digits and hyphens, with a letter first, such as \"sense-1\".")
#guard (answerTo "O:p01:TERM:3" "{\"type\": \"sense\"}").toOption.isNone
#guard (answerTo "O:p01:TERM:3" "{\"type\": \"sense\", \"sense\": \"2nd\"}").toOption.isNone
#guard answerTo "O:p01:TERM:3" "{\"type\": \"defined\"}" ==
  .error "bad-request: The value at \"answers.O:p01:TERM:3\" has no field \"unit\"."
#guard (answerTo "O:p01:TERM:3" "{\"type\": \"background\", \"unit\": \"u2\"}").toOption.isNone
#guard (answerTo "O:p01:TERM:3" "{\"type\": \"defined\", \"unit\": null}").toOption.isNone
#guard answerTo "O:p01:TERM:3" "{\"na\": \"other-sense\"}" == .ok (.na .otherSense)

-- A field that can be `null` must be there.
#guard answerTo "O:p01:BACK:3" "{}" ==
  .error "bad-request: The value at \"answers.O:p01:BACK:3\" has no field \"target\"."
#guard answerTo "O:p01:PROM:3" "{\"gloss\": \"a proof\"}" ==
  .error "bad-request: The value at \"answers.O:p01:PROM:3\" has no field \"delivered\"."
#guard answerTo "O:p01:PROM:3" "{\"gloss\": \"a proof\", \"delivered\": 7}" ==
  .error ("bad-request: The field \"answers.O:p01:PROM:3.delivered\" must be the id of a " ++
          "unit, \"outside\" or null.")
#guard answerTo "O:p01:QUEST:3" "{\"type\": \"open\"}" ==
  .error "bad-request: The value at \"answers.O:p01:QUEST:3\" has no field \"answer\"."

-- A reason for no answer is from the closed list of the kind, and it has no other field.
#guard answerTo "O:p01:CONN:3" "{\"na\": \"other-sense\"}" ==
  .error "bad-request: The field \"answers.O:p01:CONN:3.na\" must be \"quoted\"."
#guard answerTo "O:p01:REF:3" "{\"na\": \"quoted\", \"type\": \"generic\"}" ==
  .error ("bad-request: The value at \"answers.O:p01:REF:3\" has the unknown field \"type\". " ++
          "Its fields are: \"na\".")
-- An alternative has the form of its kind and a status, and it has no alternatives.
#guard answerTo "O:p01:REF:3" "{\"type\": \"generic\", \"alts\": [{\"type\": \"expletive\"}]}" ==
  .error "bad-request: The value at \"answers.O:p01:REF:3.alts[0]\" has no field \"status\"."
#guard (answerTo "O:p01:REF:3" ("{\"type\": \"generic\", \"alts\": [{\"type\": \"expletive\", " ++
    "\"status\": \"live\", \"alts\": []}]}")).toOption.isNone
#guard (answerTo "O:p01:REF:3" ("{\"type\": \"generic\", \"alts\": [{\"type\": \"none\", " ++
    "\"status\": \"live\"}]}")).toOption.isNone

-- The answers of a reading are in the order of the obligations, whatever their order in
-- the object is.
#guard (decode ("{\"reader\": " ++ b1 ++ ", \"answers\": {\"O:p02:REF:0\": {\"type\": " ++
    "\"generic\"}, \"O:p01:REF:10\": {\"type\": \"generic\"}, \"O:p01:CONN:10\": {\"type\": " ++
    "\"none\"}, \"O:p01:REF:9\": {\"type\": \"generic\"}}}")).map
    (·.answers.map (·.1.toString)) ==
  .ok ["O:p01:REF:9", "O:p01:REF:10", "O:p01:CONN:10", "O:p02:REF:0"]

/-! ## The records of the readers of a version -/

/-- The ids and the roles of the records in the field `readers` with the JSON text `text`, or
the code and the message of the rejection. -/
def records (text : String) : Except String (List (String × String)) :=
  let request := Json.mkObj [("readers", (Json.parse text).toOption.getD .null)]
  match (Cursor.top request).anyObject >>= (·.readers) with
  | .ok found => .ok (found.map fun reader => (reader.id, reader.role.name))
  | .error rejection => .error s!"{rejection.code}: {rejection.message}"

-- The field has the record of each reader, by the name of the reader. A request with no such
-- field has no record.
#guard records ("{\"b1\": " ++ b1 ++ ", \"a1\": " ++
    ((b1.replace "b1" "a1").replace "blind" "author") ++ "}") ==
  .ok [("a1", "author"), ("b1", "blind")]
#guard records "null" == .ok [] && records "{}" == .ok []
#guard records ("{\"b2\": " ++ b1 ++ "}") ==
  .error ("other-reader: The record at \"readers.b2\" is the record of the reader \"b1\". " ++
          "The name of a record is the name of its reader.")
#guard records ("{\"B1\": " ++ b1 ++ "}") ==
  .error ("bad-request: The field \"readers\" has the name \"B1\", which is not the name " ++
          "of a reader: lower-case letters, digits and hyphens, with a letter first, such as " ++
          "\"b1\", and not the word \"intent\".")
#guard records "{\"b1\": {\"id\": \"b1\"}}" ==
  .error "bad-request: The value at \"readers.b1\" has no field \"saw\"."
#guard records "{\"b1\": null}" ==
  .error "bad-request: The field \"readers.b1\" must be an object."

/-! ## The record of a stored reading -/

/-- A SHA-256 of the tests. -/
def sha : String := String.ofList (List.replicate 64 'a')

/-- The stored reading in a JSON text, or the message of the rejection. -/
def stored (text : String) : Except String Stored :=
  match Json.parse text with
  | .error message => .error message
  | .ok json =>
    match ({ path := "reading", value := json } : Cursor).stored with
    | .ok found => .ok found
    | .error rejection => .error s!"{rejection.code}: {rejection.message}"

/-- The record of the reading of the worked example, as JSON text: the reading with the
schema id and the stamp of its paragraph. -/
def record : String :=
  "{\"schema\": \"baroco/0.1\", \"paras\": {\"p01\": \"" ++ sha ++ "\"}, " ++ worked.drop 1

-- The record has the reading and the stamp of each paragraph, and it is the same after a
-- round trip.
#guard stored record == .ok { reading, stamps := [(⟨1⟩, sha)] }
#guard (storedJson { reading, stamps := [(⟨1⟩, sha)] }).compress = compact record
#guard (stored (storedJson { reading, stamps := [(⟨1⟩, sha)] }).compress) ==
  .ok { reading, stamps := [(⟨1⟩, sha)] }
-- The stamps are in the order of the numbers of the paragraphs.
#guard (stored (record.replace "\"p01\": \"" ("\"p100\": \"" ++ sha ++ "\", \"p11\": \""))).map
    (·.stamps.map (·.1.number)) == .ok [11, 100]

-- A record has its schema id, its stamps and each section.
#guard stored ("{" ++ worked.drop 1) ==
  .error "bad-request: The value at \"reading\" has no field \"schema\"."
#guard stored (record.replace "baroco/0.1" "baroco/9.9") ==
  .error "bad-request: The field \"reading.schema\" must be \"baroco/0.1\"."
#guard stored ("{\"schema\": \"baroco/0.1\", \"paras\": {}, \"reader\": " ++ b1 ++ ", " ++
    "\"chains\": [], \"units\": []}") ==
  .error "bad-request: The record at \"reading\" has no section \"answers\"."
#guard stored (record.replace sha "abc") ==
  .error ("bad-request: The field \"reading.paras.p01\" must be a SHA-256: 64 hexadecimal " ++
          "digits in lower case.")
#guard stored (record.replace "\"p01\": \"a" "\"1\": \"a") ==
  .error ("bad-request: The field \"reading.paras\" has the name \"1\", which is not a " ++
          "paragraph id such as \"p01\".")
#guard isSha256 sha && !isSha256 (String.ofList (List.replicate 63 'a')) &&
  !isSha256 (sha.replace "a" "A") && !isSha256 (sha.replace "a" "g")

/-! ## The reviews of the forms of another reader -/

/-- A reading with reviews of two forms of the reader `b1`, as JSON text. -/
def reviewing : String :=
  "{\"reader\": " ++ b1 ++ ", \"reviews\": {\"b1\": {" ++
  "\"P1\": {\"say\": \" each event has a cause \", \"answer\": \"more\", " ++
  "\"note\": \" The sentence does not say this. \"}, " ++
  "\"C1\": {\"say\": \"one thing caused each event\", \"answer\": \"same\"}}}}"

-- The section `reviews` has, for a reader and a proposition, the form in words that the
-- reviewer read, the answer, and a note. The texts have no space at their ends.
#guard (decode reviewing).toOption.map (·.reviews) =
  some [{ reader := "b1", prop := "C1", say := "one thing caused each event", answer := .same },
        { reader := "b1", prop := "P1", say := "each event has a cause", answer := .more
          note := "The sentence does not say this." }]
-- The JSON form has the reviews by the reader and by the proposition. A review with no note
-- has no field for it, and a reading with no review has no section.
#guard ((decode reviewing).toOption.map encode) = some (compact
  ("{\"reader\": " ++ b1 ++ ", \"chains\": [], \"units\": [], \"answers\": {}, " ++
   "\"reviews\": {\"b1\": {" ++
   "\"P1\": {\"say\": \"each event has a cause\", \"answer\": \"more\", " ++
   "\"note\": \"The sentence does not say this.\"}, " ++
   "\"C1\": {\"say\": \"one thing caused each event\", \"answer\": \"same\"}}}}"))
#guard !((decode worked).toOption.map encode).any fun text => (text.splitOn "reviews").length > 1
-- An answer of another list, a review with no words, and a name that is no name of a reader
-- or of a proposition.
#guard decode ("{\"reader\": " ++ b1 ++ ", \"reviews\": {\"b1\": {\"P1\": " ++
    "{\"say\": \"x\", \"answer\": \"equal\"}}}}") ==
  .error ("bad-request: The field \"reviews.b1.P1.answer\" must be \"same\", \"more\", " ++
          "\"less\" or \"different\".")
#guard decode ("{\"reader\": " ++ b1 ++ ", \"reviews\": {\"b1\": {\"P1\": " ++
    "{\"say\": \"  \", \"answer\": \"same\"}}}}") ==
  .error ("bad-request: The field \"reviews.b1.P1.say\" must have the form in words that " ++
          "the reviewer read.")
#guard (decode ("{\"reader\": " ++ b1 ++ ", \"reviews\": {\"B 1\": {}}}")).toOption.isNone
#guard (decode ("{\"reader\": " ++ b1 ++ ", \"reviews\": {\"b1\": {\"p 1\": " ++
    "{\"say\": \"x\", \"answer\": \"same\"}}}}")).toOption.isNone
#guard (decode ("{\"reader\": " ++ b1 ++ ", \"reviews\": []}")).toOption.isNone

end BarocoTest.Wire.Reading
