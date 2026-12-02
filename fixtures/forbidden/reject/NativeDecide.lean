/-- A proof that trusts the compiler. -/
theorem trusted : 2 + 2 = 4 := by native_decide
