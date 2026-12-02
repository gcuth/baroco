/-- Compiled code from C. -/
@[extern "c_add"] def add (a b : Nat) : Nat := a + b
