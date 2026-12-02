/-- A parser may be partial in the wire layer. -/
partial def skip (n : Nat) : Nat := skip (n + 1)
