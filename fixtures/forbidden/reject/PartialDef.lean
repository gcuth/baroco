/-- A function that the kernel cannot evaluate. -/
partial def loop (n : Nat) : Nat := loop (n + 1)
