import A403329.Basic

/-! # Checks on the finished proof

Run with `lake env lean Check.lean` after `lake build`.

1. `#print axioms` lists every axiom a theorem depends on. The only acceptable output is the
   three standard ones: `propext`, `Classical.choice`, `Quot.sound`. `sorryAx` must not appear.
2. `bruteMin` computes the minimum directly from the definitions, over every arrangement, so
   the Lean definitions can be compared with the published OEIS data 1, 1, 7, 24, 82, 280.
3. The closed form is compared with the terms on the OEIS record up to n = 16. -/

open A403329

#print axioms A403329.minimum_permanent
#print axioms A403329.recurrence
#print axioms A403329.recurrence_int
#print axioms A403329.permanent_HT
#print axioms A403329.a_zero
#print axioms A403329.a_one
#print axioms A403329.a_two
#print axioms A403329.a_three

/-- Brute-force minimum over all (n+1)! arrangements, straight from the definitions. -/
def bruteMin (n : ℕ) : WithTop ℕ :=
  ((Finset.univ : Finset (Equiv.Perm (Fin (n + 1)))).image fun σ => (M n σ).permanent).min

-- Expected: [some 1, some 1, some 7, some 24, some 82, some 280]
#eval (List.range 6).map bruteMin

-- The matrix for n = 4 with the minimizing arrangement (subdiagonal 1, first row 2 3 4 5).
#eval (List.finRange 4).map fun i => (List.finRange 4).map fun j => M 4 (finRotate 5) i j

-- A003480 at n = 2..16 equals the terms of A403329 on the OEIS record
-- (published data for n = 2..10, history page for n = 11..16).
example : (List.range 15).map (fun k => A003480 (k + 2)) =
    [7, 24, 82, 280, 956, 3264, 11144, 38048, 129904, 443520, 1514272, 5170048,
     17651648, 60266496, 205762688] := by decide

-- The theorem statements, exactly as Lean holds them.
#check @minimum_permanent
#check @recurrence
#check @recurrence_int
