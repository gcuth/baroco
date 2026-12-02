import Baroco.Style.Structural

/-!
# The pack `clarity`

The rules of the pack `clarity` of the specification, appendix A. Each of
them needs a syntax annotation or a reading. This build has the rules that
need the syntax layer.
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

/-- `STY-S13`: a late subject. -/
def styS13 : Rule :=
  onTree "STY-S13" "Late subject"
    "Move the subject to the start of the sentence, or divide the sentence." lateSubjects

/-- The pack `clarity`. -/
def clarity : Pack := { name := "clarity", rules := [styS10, styS11, styS13] }

end Baroco.Style.Pack
