import Baroco.Style.Reading
import Baroco.Style.Structural

/-!
# The pack `clarity`

The rules of the pack `clarity` of the specification, appendix A. Each rule
`STY-S` of the pack needs a syntax annotation, and one of them needs a
reading too. The rules `STY-P` of the pack need a reading.
-/

namespace Baroco.Style.Pack

/-- A rule that needs the syntax layer and gives a warning for what a detector finds. -/
private def onTree (id title repair : String) (detect : Doc → List Hit) : Rule :=
  { id, title, detect
    needs := [.words, .syntax]
    severity := .warn
    repairs := [repair] }

/-- `STY-S10`: agentless passives, more than 1 for each 10 clauses. -/
def styS10 : Rule :=
  { onTree "STY-S10" "Agentless passive"
      "Name who does the action, or say why the agent is not important." agentlessPassives
    with budget := some (.share 1 10) }

/-- `STY-S11`: an action hidden in a noun. -/
def styS11 : Rule :=
  onTree "STY-S11" "Action hidden in a noun" "Use a verb for the action: say who does what."
    hiddenActions

/-- `STY-S12`: an inanimate actor. The rule needs a reading too: the reader says what the
subject of a verb is about. -/
def styS12 : Rule :=
  { onTree "STY-S12" "Inanimate actor"
      "Name the person who does the action, or use a verb for what the thing does."
      inanimateActors
    with needs := [.words, .syntax, .reading] }

/-- `STY-S13`: a late subject. -/
def styS13 : Rule :=
  onTree "STY-S13" "Late subject"
    "Move the subject to the start of the sentence, or divide the sentence." lateSubjects

/-- `STY-S14`: stacked asides. -/
def styS14 : Rule :=
  onTree "STY-S14" "Stacked asides" "Divide the sentence, or remove an aside." stackedAsides

/-- `STY-S15`: a noun stack. -/
def styS15 : Rule :=
  onTree "STY-S15" "Noun stack"
    ("Show how the nouns relate, with a preposition or a verb. If a noun is a term of the " ++
     "field, register it as technical.")
    nounStacks

/-- `STY-S16`: a dramatic dash or colon. A dash is a ban, and a colon is a warning. -/
def styS16 : Rule :=
  { onTree "STY-S16" "Dramatic dash or colon"
      "Write two sentences, or join the clauses with a word that says how they relate."
      dramaticMarks
    with severity := .ban }

/-- `STY-S17`: a cleft for emphasis. -/
def styS17 : Rule :=
  onTree "STY-S17" "Cleft for emphasis" "State the point directly, with its subject first."
    clefts

/-- `STY-S18`: a bare relative clause. -/
def styS18 : Rule :=
  onTree "STY-S18" "Bare relative clause"
    "Use a modifier before the noun in the place of the clause, or let the clause say more."
    bareRelatives

/-- A rule that needs a reading, reads the sentences, and gives a warning for what a detector
finds. With a syntax annotation in force, the sentences are those of the annotation. -/
private def onReading (id title repair : String) (detect : Doc → List Hit) : Rule :=
  onSentences { id, title, detect
                needs := [.words, .reading]
                severity := .warn
                repairs := [repair] }

/-- `STY-P04`: a closing sentence that adds nothing. -/
def styP04 : Rule :=
  onReading "STY-P04" "Closing sentence adds nothing"
    "Remove the sentence, or say something new in it." emptyClosings

/-- `STY-P05`: unconnected neighbours. -/
def styP05 : Rule :=
  onReading "STY-P05" "Unconnected neighbours"
    "Say how the sentence follows from the sentence before it, or start a new paragraph."
    unconnected

/-- `STY-P06`: a contrast with nothing. -/
def styP06 : Rule :=
  onReading "STY-P06" "Contrast with nothing"
    "Say what the sentence is in contrast with, or use another connective." emptyContrasts

/-- The pack `clarity`. -/
def clarity : Pack :=
  { name := "clarity"
    rules := [styS10, styS11, styS12, styS13, styS14, styS15, styS16, styS17, styS18, styP04,
              styP05, styP06] }

end Baroco.Style.Pack
