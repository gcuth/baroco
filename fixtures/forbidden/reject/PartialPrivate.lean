/-- A private function that the kernel cannot evaluate. -/
private partial def loop (n : Nat) : Nat := loop (n + 1)
