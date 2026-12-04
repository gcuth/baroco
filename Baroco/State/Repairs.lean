/-!
# The repairs of the checks of the coherence of a text

A finding says what an author can do about it (the specification, section
10.2). Each check has its repairs in one table, so each finding of a check
has the same repairs, and a test can read all of them. The table has the
checks of the reader state (`READ-`) and the checks of the argument map
(`ARG-`, section 11.2): they are the checks of tier T3.
-/

namespace Baroco.State

/-- The repairs of each check: the id of the check, and what an author can do about a
finding of it. -/
def repairs : List (String × List String) :=
  [("READ-TERM-UNDEF",
    ["Define the term before its first use.",
     "If the readers of the text know the term, add it to the background of the profile."]),
   ("READ-TERM-LATE",
    ["Move the definition before the first use of the term.",
     "Say at the first use that the definition comes later."]),
   ("READ-TERM-CIRC",
    ["Define one of the terms with words that the reader knows before the definition."]),
   ("READ-TERM-REDEF",
    ["Give the term one definition.", "Use a second term for the second sense."]),
   ("READ-REF-NONE",
    ["Name the thing before the word that refers to it.",
     "If the text names the thing after the word, give the answer the flag cataphoric."]),
   ("READ-PROM-UNPAID",
    ["Deliver what the text promises, or remove the promise.",
     "If another part of the work delivers it, say where."]),
   ("READ-BACK-MISSING",
    ["Say before these words what they point at, or remove the back reference."]),
   ("READ-QUEST-OPEN",
    ["Answer the question in the text.",
     "If the text does not answer the question, say so, or remove the question."]),
   ("READ-CLAIM-BARE",
    ["Give an argument, a source or an example for the claim.",
     "If the readers of the text accept the claim, say that the text takes it as given."]),
   ("READ-THESIS-NONE",
    ["State the thesis of the text in one sentence."]),
   ("READ-ORPHAN",
    ["Say what the claim supports, or what supports it.",
     "If the argument does not need the claim, remove it."]),
   ("READ-INFER-UNMARKED",
    ["Signal the inference with a connective, such as \"so\" or \"because\"."]),
   ("READ-MARK-NOINFER",
    ["State the premises of the inference.",
     "If the word signals no inference here, use another word."]),
   ("READ-PREM-LATE",
    ["State the premise before the conclusion.",
     "Say at the conclusion that a reason comes later."]),
   ("READ-SUPP-OPEN",
    ["State what follows from the supposition: the conditional that it supports, or the " ++
       "denial of the supposition.",
     "If the argument does not need the supposition, remove it."]),
   ("READ-SUPP-LEAK",
    ["State the conditional that the supposition supports.",
     "Mark where the supposition ends."]),
   ("READ-OBJ-OPEN",
    ["Reply to the objection, or grant its point.",
     "If the text leaves the objection open, say so."]),
   ("READ-ATTR-UNCLEAR",
    ["Say if you hold the view, or reject it.",
     "Mark where the view of the other holder ends."]),
   ("READ-COMMIT-CLASH",
    ["Remove one of the claims that the finding names, or limit it.",
     "If two of the claims use a word in two senses, name the senses.",
     "If a form says more than its sentence says, correct the form with reading_put."]),
   ("READ-BACKGROUND",
    ["Make sure that the readers of the text know each of these terms, or define the term " ++
       "before its first use."]),
   ("ARG-SHAPE",
    ["Give each premise of the step the slot that it fills in the scheme of the step.",
     "Give a step with more than six premises as two steps or more."]),
   ("ARG-SLOT-OPEN",
    ["State the premise that the scheme needs.",
     "If the text states the premise, give it to the step with its slot."]),
   ("ARG-CQ",
    ["Answer the question in the text.",
     "If the text does not answer the question, limit the conclusion to what the step " ++
       "supports."]),
   ("ARG-THIN",
    ["Give more examples, or limit the general claim to the examples that the text gives.",
     "Show a premise that the text promises to show before the step that uses it."]),
   ("ARG-BARE",
    ["Give a source, an example or an argument for a premise of the argument.",
     "If the readers of the text accept the premises, say that the text takes them as " ++
       "given."]),
   ("ARG-STRICT-UNPROVED",
    ["If the conclusion is not necessary, present the step as probable.",
     "If the conclusion is necessary, state each premise that it needs: a step that the " ++
       "checks of the logic prove is strict, and such an attack has no effect on it."]),
   ("ARG-THESIS-OUT",
    ["Support what the finding names: give a ground for the premise, reply to the attack " ++
       "on the step, or repair the step that is not valid.",
     "If the argument does not support the thesis, limit the thesis to what the argument " ++
       "supports.",
     "For a step that is not valid, call check with the tier T4: the finding LOG-GAP has the " ++
       "situation that refutes the step."])]

/-- The repairs of a check. A check that the table does not have has none. -/
def repairsOf (check : String) : List String := (repairs.lookup check).getD []

end Baroco.State
