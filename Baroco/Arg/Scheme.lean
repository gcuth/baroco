/-!
# The schemes of argument

A step of an argument map can have a scheme: the pattern of reasoning that it
follows (the specification, section 11.2). The list of the schemes is that
of Walton, Reed and Macagno, *Argumentation Schemes* (2008), abridged, with
two schemes for the steps that the text presents as necessary: a deduction
and the use of a definition.

A scheme says three things about a step:

* the slots that a premise can fill, and the slots that a premise must fill.
  A slot is the part that a premise plays in the scheme: the expert and what
  the expert said, the case and the general claim, the goal and the means;
* its critical questions: the questions that a careful reader asks of a step
  with this scheme;
* for each critical question, the way of the attack that an open question
  brings (ASPIC+): it denies a premise, it denies that the premises support
  the conclusion, or it denies the conclusion.

This module is a port of `LangLib/World/Rules.lean` of StoryLangLib
(github.com/kiranandcode/StoryLangLib, commit `47f8343`, MIT licence; the
notice is in `LICENSES/StoryLangLib.txt`): the list of the schemes, the slots
of each scheme, and the critical questions with their attacks.
-/

namespace Baroco.Arg

/-- The way in which a step attacks another step (ASPIC+). -/
inductive How where
  /-- The conclusion of the attacker denies the conclusion of the target. -/
  | rebut
  /-- The conclusion of the attacker denies that the premises of the target support its
  conclusion. -/
  | undercut
  /-- The conclusion of the attacker denies a premise of the target. -/
  | undermine
  deriving DecidableEq, Repr

namespace How

/-- Each way. -/
def all : List How := [.rebut, .undercut, .undermine]

/-- The name of a way on the wire. -/
def name : How → String
  | .rebut => "rebut"
  | .undercut => "undercut"
  | .undermine => "undermine"

/-- The way with the name `name`. -/
def parse (name : String) : Option How := all.find? (·.name == name)

end How

/-- The part that a premise plays in the scheme of its step. -/
inductive Slot where
  /-- A premise of a deduction. -/
  | premise
  /-- What a term means. -/
  | definition
  /-- A general claim. -/
  | general
  /-- An instance of a general claim. -/
  | inst
  /-- A condition under which something holds. -/
  | condition
  /-- A limit of what the step claims. -/
  | limit
  /-- What somebody wants to reach. -/
  | goal
  /-- What is wrong now. -/
  | problem
  /-- The action that reaches the goal. -/
  | means
  /-- The action is possible. -/
  | feasible
  /-- Who acts. -/
  | who
  /-- What a task needs. -/
  | needs
  /-- What somebody or something provides. -/
  | provides
  /-- A case: an example or a counterexample. -/
  | case
  /-- What the case shows. -/
  | result
  /-- What somebody observed. -/
  | observed
  /-- An explanation of what somebody observed. -/
  | explanation
  /-- A rival explanation. -/
  | rival
  /-- A principle that the step applies. -/
  | principle
  /-- A cause. -/
  | cause
  /-- An effect. -/
  | effect
  /-- The case that an analogy starts from. -/
  | source
  /-- The case that an analogy is about. -/
  | target
  /-- The respect in which two cases are alike. -/
  | similarity
  /-- Work that somebody did before. -/
  | pastWork
  /-- What somebody says about their own ability. -/
  | selfAssessment
  /-- Who the expert is. -/
  | expert
  /-- What somebody perceived. -/
  | perceived
  /-- What somebody said. -/
  | said
  /-- Who the witness is. -/
  | witness
  /-- How somebody was in a position to know. -/
  | access
  /-- A sign of something. -/
  | sign
  deriving DecidableEq, Repr

namespace Slot

/-- Each slot. -/
def all : List Slot :=
  [.premise, .definition, .general, .inst, .condition, .limit, .goal, .problem, .means,
   .feasible, .who, .needs, .provides, .case, .result, .observed, .explanation, .rival,
   .principle, .cause, .effect, .source, .target, .similarity, .pastWork, .selfAssessment,
   .expert, .perceived, .said, .witness, .access, .sign]

/-- The name of a slot on the wire. -/
def name : Slot → String
  | .premise => "premise"
  | .definition => "definition"
  | .general => "general"
  | .inst => "instance"
  | .condition => "condition"
  | .limit => "limit"
  | .goal => "goal"
  | .problem => "problem"
  | .means => "means"
  | .feasible => "feasible"
  | .who => "who"
  | .needs => "needs"
  | .provides => "provides"
  | .case => "case"
  | .result => "result"
  | .observed => "observed"
  | .explanation => "explanation"
  | .rival => "rival"
  | .principle => "principle"
  | .cause => "cause"
  | .effect => "effect"
  | .source => "source"
  | .target => "target"
  | .similarity => "similarity"
  | .pastWork => "past-work"
  | .selfAssessment => "self-assessment"
  | .expert => "expert"
  | .perceived => "perceived"
  | .said => "said"
  | .witness => "witness"
  | .access => "access"
  | .sign => "sign"

/-- The slot with the name `name`. -/
def parse (name : String) : Option Slot := all.find? (·.name == name)

end Slot

/-- A scheme of argument. -/
inductive Scheme where
  /-- The conclusion follows from the premises of necessity. -/
  | deduction
  /-- The conclusion follows from what a term means. -/
  | definition
  /-- From examples to a general claim. -/
  | example
  /-- From a goal and a means to an action (practical reasoning). -/
  | practical
  /-- From what somebody observed to its best explanation. -/
  | abduction
  /-- From past work to the ability to do new work. -/
  | trackRecord
  /-- From what an expert said. -/
  | expert
  /-- From a cause to its effect. -/
  | cause
  /-- From a similar case. -/
  | analogy
  /-- From what a task needs and what somebody provides. -/
  | requirement
  /-- From a case against a general claim. -/
  | counterexample
  /-- From what somebody perceived. -/
  | perception
  /-- From what a witness said. -/
  | testimony
  /-- From a sign of something. -/
  | sign
  /-- From a rule and its condition. -/
  | rule
  deriving DecidableEq, Repr

namespace Scheme

/-- Each scheme. -/
def all : List Scheme :=
  [.deduction, .definition, .example, .practical, .abduction, .trackRecord, .expert, .cause,
   .analogy, .requirement, .counterexample, .perception, .testimony, .sign, .rule]

/-- The name of a scheme on the wire. -/
def name : Scheme → String
  | .deduction => "deduction"
  | .definition => "definition"
  | .example => "example"
  | .practical => "practical"
  | .abduction => "abduction"
  | .trackRecord => "track-record"
  | .expert => "expert"
  | .cause => "cause"
  | .analogy => "analogy"
  | .requirement => "requirement"
  | .counterexample => "counterexample"
  | .perception => "perception"
  | .testimony => "testimony"
  | .sign => "sign"
  | .rule => "rule"

/-- The scheme with the name `name`. -/
def parse (name : String) : Option Scheme := all.find? (·.name == name)

/-- The slots that a premise of a step with the scheme can fill. -/
def allowed : Scheme → List Slot
  | .deduction => [.premise, .general, .inst, .condition, .definition]
  | .definition => [.definition, .premise]
  | .example => [.case, .result, .cause, .principle, .general]
  | .practical => [.goal, .problem, .means, .feasible, .who, .limit, .needs]
  | .abduction => [.observed, .explanation, .rival, .principle, .general]
  | .trackRecord => [.pastWork, .selfAssessment, .similarity]
  | .expert => [.expert, .said, .access]
  | .cause => [.cause, .effect, .condition, .limit, .general]
  | .analogy => [.source, .target, .similarity]
  | .requirement => [.needs, .provides, .limit, .general]
  | .counterexample => [.case, .general]
  | .perception => [.perceived, .access, .condition]
  | .testimony => [.said, .witness, .access]
  | .sign => [.sign, .general]
  | .rule => [.condition, .general]

/-- The slots that a premise of a step with the scheme must fill. A required slot that no
premise fills is a premise that the argument needs and the text does not state. -/
def required : Scheme → List Slot
  | .deduction => []
  | .definition => [.definition]
  | .example => [.case]
  | .practical => [.goal, .means]
  | .abduction => [.observed, .rival]
  | .trackRecord => [.pastWork]
  | .expert => [.expert, .said]
  | .cause => [.cause]
  | .analogy => [.source, .target, .similarity]
  | .requirement => [.needs, .provides]
  | .counterexample => [.case, .general]
  | .perception => [.perceived]
  | .testimony => [.said]
  | .sign => [.sign]
  | .rule => [.condition]

/-- The critical questions of a scheme, each with the way of the attack that an open
question brings. -/
def questions : Scheme → List (String × How)
  | .deduction | .definition | .rule => []
  | .example =>
    [("Is the example true?", .undermine),
     ("Is the example typical of the things that the general claim is about?", .undercut),
     ("Are there enough examples?", .undercut),
     ("Are there counterexamples?", .rebut),
     ("Did special circumstances make the example work?", .undercut)]
  | .practical =>
    [("Is the action possible?", .undermine),
     ("Do other actions reach the goal?", .undercut),
     ("Is this action the best of them?", .undercut),
     ("Does the goal conflict with other goals?", .rebut),
     ("What are the side effects and the costs of the action?", .rebut)]
  | .abduction =>
    [("Does the explanation account for what was observed?", .undercut),
     ("Is another explanation better, or as good?", .rebut),
     ("How thorough was the search for other explanations?", .undercut),
     ("Is it better to wait for more evidence?", .undercut)]
  | .trackRecord =>
    [("Is the past work relevant to the new task?", .undercut),
     ("Can somebody else verify the record?", .undermine),
     ("Does the new task need something that the record does not show?", .undercut)]
  | .expert =>
    [("Is the source an expert?", .undermine),
     ("Is the source an expert in the field of the claim?", .undercut),
     ("What exactly did the source say?", .undermine),
     ("Is the source reliable and without bias?", .undercut),
     ("Do other experts agree?", .rebut),
     ("Does what the source said rest on evidence?", .undercut)]
  | .cause =>
    [("How strong is the causal link?", .undercut),
     ("Is the evidence for the causal link good enough?", .undermine),
     ("Can other factors interfere?", .undercut)]
  | .analogy =>
    [("Are the two cases alike in the respects that matter?", .undercut),
     ("Is there a relevant difference between the two cases?", .undercut),
     ("Is there another analogy with the opposite conclusion?", .rebut)]
  | .requirement =>
    [("Is the list of the needs complete?", .undercut),
     ("Is each thing that is provided shown?", .undermine),
     ("Do others provide the same?", .rebut)]
  | .counterexample =>
    [("Is the counterexample real?", .undermine),
     ("Is the counterexample in the scope of the general claim?", .undercut),
     ("Can a small change of the general claim leave the counterexample out?", .rebut)]
  | .perception =>
    [("Was the perceiver in a position to perceive it?", .undermine),
     ("Can the perception be a mistake?", .undercut)]
  | .testimony =>
    [("Was the witness in a position to know?", .undermine),
     ("Is the witness honest, with no reason to deceive?", .undercut),
     ("Does the testimony agree with the other evidence?", .rebut)]
  | .sign =>
    [("Is the sign reliable for this conclusion?", .undercut),
     ("Does the sign have another cause?", .rebut)]

end Scheme

/-- The largest number of premises of one step. A step with more premises is more than one
step: some of its premises support a claim between them and the conclusion. -/
def maxPremises : Nat := 6

end Baroco.Arg
