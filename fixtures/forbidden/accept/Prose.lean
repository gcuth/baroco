/-!
The checker rejects each axiom outside the permitted set.
A partial function is not on the checking path. External tools are optional.
-/

/-- The output of `#print axioms` names the axioms of a theorem. -/
def axiomsLine : String := "depends on axioms: [propext]"
