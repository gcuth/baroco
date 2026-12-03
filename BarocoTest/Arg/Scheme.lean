import Baroco.Arg.Scheme

/-!
# Tests for `Baroco.Arg.Scheme`
-/

namespace BarocoTest.Arg.Scheme

open Baroco.Arg

-- The names of the ways of an attack, of the slots and of the schemes are words of closed
-- lists: a name names one value.
#guard How.all.map (·.name) = ["rebut", "undercut", "undermine"]
#guard How.all.all fun how => How.parse how.name == some how
#guard How.parse "defeat" = none
#guard Slot.all.length = 32 && (Slot.all.map (·.name)).eraseDups.length = 32
#guard Slot.all.all fun slot => Slot.parse slot.name == some slot
#guard (Slot.parse "instance", Slot.parse "past-work", Slot.parse "inst") =
  (some .inst, some .pastWork, none)
#guard Scheme.all.map (·.name) =
  ["deduction", "definition", "example", "practical", "abduction", "track-record", "expert",
   "cause", "analogy", "requirement", "counterexample", "perception", "testimony", "sign",
   "rule"]
#guard Scheme.all.all fun scheme => Scheme.parse scheme.name == some scheme
#guard Scheme.parse "induction" = none

-- A slot that a scheme needs is a slot that the scheme has, and no scheme has a slot two
-- times.
#guard Scheme.all.all fun scheme => scheme.required.all scheme.allowed.contains
#guard Scheme.all.all fun scheme => scheme.allowed.eraseDups == scheme.allowed
#guard Scheme.all.all fun scheme => !scheme.allowed.isEmpty
-- Each slot is a slot of one scheme at least.
#guard Slot.all.all fun slot => Scheme.all.any (·.allowed.contains slot)
-- The schemes of the specification, section 11.2, after Walton, Reed and Macagno.
#guard Scheme.expert.allowed = [.expert, .said, .access]
#guard Scheme.expert.required = [.expert, .said]
#guard Scheme.analogy.required = [.source, .target, .similarity]
#guard Scheme.deduction.required = [] && Scheme.counterexample.required = [.case, .general]

-- A step that the text presents as necessary has no critical question. Each other scheme
-- has two questions or more, each is a question, and each brings one way of attack.
#guard (Scheme.all.filter (·.questions.isEmpty)).map (·.name) = ["deduction", "definition", "rule"]
#guard Scheme.all.all fun scheme => scheme.questions.isEmpty || scheme.questions.length ≥ 2
#guard Scheme.all.all fun scheme => scheme.questions.all (·.1.endsWith "?")
#guard Scheme.all.all fun scheme =>
  (scheme.questions.map (·.1)).eraseDups.length == scheme.questions.length
#guard (Scheme.all.map (·.questions.length)).sum = 42
#guard Scheme.expert.questions.map (·.2) =
  [.undermine, .undercut, .undermine, .undercut, .rebut, .undercut]
#guard (Scheme.example.questions.getD 2 ("", .rebut)) = ("Are there enough examples?", .undercut)
#guard maxPremises = 6

/-! ## The kernel evaluates the tables -/

example : Scheme.all.all (fun scheme => scheme.required.all scheme.allowed.contains) = true := by
  decide +kernel

end BarocoTest.Arg.Scheme
