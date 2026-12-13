/-
OEIS A403329: the minimum permanent of an n x n Hessenberg-Toeplitz matrix
whose n + 1 distinct entries are the integers 1, ..., n + 1.

Main results (all checked by Lean, no `sorry`, no extra axioms):

* `A403329.minimum_permanent`: for every n ≥ 2 the minimum equals A003480(n).
* `A403329.recurrence`: any sequence a(n) of these minima satisfies
  a(n) + 2 a(n-2) = 4 a(n-1) for n ≥ 4, i.e. a(n) = 4 a(n-1) - 2 a(n-2).
* `A403329.a_zero`, `a_one`, `a_two`, `a_three`: the small cases 1, 1, 7, 24. The main theorem
  is for n ≥ 2 only (a(1) = 1 while A003480(1) = 2).
-/
import Mathlib

open Finset

namespace A403329

/-! ## 1. The recursion `P`

`P w 0 = 1` and `P w (n+1) = ∑_{j ≤ n} w j * P w (n - j)`.
`P w n` is the sum, over compositions of `n`, of the product of the weights of the parts
(`w j` is the weight of a part of size `j + 1`). -/

/-- The recursion that computes the permanent. -/
def P (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => 1
  | n + 1 => ∑ j : Fin (n + 1), w j * P w (n - j)

@[simp] lemma P_zero (w : ℕ → ℕ) : P w 0 = 1 := by rw [P]

lemma P_succ (w : ℕ → ℕ) (n : ℕ) :
    P w (n + 1) = ∑ j ∈ range (n + 1), w j * P w (n - j) := by
  rw [P, Finset.sum_range]

/-! ## 2. Generating functions and the comparison lemma -/

section PowerSeries

open PowerSeries

/-- The weight series `∑ w j X^(j+1)`. -/
noncomputable def W (w : ℕ → ℕ) : ℕ⟦X⟧ := X * PowerSeries.mk w

/-- The series `∑ P w n X^n`. -/
noncomputable def G (w : ℕ → ℕ) : ℕ⟦X⟧ := PowerSeries.mk (P w)

lemma coeff_W_mul (w : ℕ → ℕ) (Φ : ℕ⟦X⟧) (n : ℕ) :
    coeff n (W w * Φ) = ∑ c ∈ range n, w c * coeff (n - 1 - c) Φ := by
  cases n with
  | zero => simp [W, mul_assoc]
  | succ m =>
    rw [W, mul_assoc, coeff_succ_X_mul, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp [coeff_mk]

lemma G_eq (w : ℕ → ℕ) : G w = 1 + W w * G w := by
  ext n
  cases n with
  | zero => simp [G, W, mul_assoc]
  | succ m =>
    rw [map_add, coeff_W_mul, coeff_one]
    simp only [G, coeff_mk, P_succ]
    simp

/-- Pure algebra: if `A = 1 + V A` and `B = 1 + U B` then `A + U (A B) = B + V (A B)`. -/
lemma key {S : Type*} [CommSemiring S] (A B V U : S) (hA : A = 1 + V * A) (hB : B = 1 + U * B) :
    A + U * (A * B) = B + V * (A * B) := by
  have h1 : A + U * (A * B) = A * B := by
    calc A + U * (A * B) = A * (1 + U * B) := by ring
      _ = A * B := by rw [← hB]
  have h2 : B + V * (A * B) = A * B := by
    calc B + V * (A * B) = (1 + V * A) * B := by ring
      _ = A * B := by rw [← hA]
  rw [h1, h2]

/-- Coefficients of the product `G v * G u`. -/
noncomputable def R (v u : ℕ → ℕ) (t : ℕ) : ℕ := coeff t (G v * G u)

lemma R_mono (v u : ℕ → ℕ) (hu : 1 ≤ u 0) : Monotone (R v u) := by
  refine monotone_nat_of_le_succ fun t => ?_
  have h1 : G v * G u = G v + W u * (G v * G u) := by
    have hB := G_eq u
    calc G v * G u = G v * (1 + W u * G u) := by rw [← hB]
      _ = G v + W u * (G v * G u) := by ring
  have h2 : R v u (t + 1) = P v (t + 1) + ∑ c ∈ range (t + 1), u c * R v u (t + 1 - 1 - c) := by
    unfold R
    conv_lhs => rw [h1]
    rw [map_add, coeff_W_mul]
    simp [G, coeff_mk]
  have h3 : u 0 * R v u t ≤ ∑ c ∈ range (t + 1), u c * R v u (t + 1 - 1 - c) := by
    have := Finset.single_le_sum (f := fun c => u c * R v u (t + 1 - 1 - c))
      (fun i _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.succ_pos t))
    simpa using this
  have h4 : R v u t ≤ u 0 * R v u t := Nat.le_mul_of_pos_left _ hu
  omega

lemma P_identity (v u : ℕ → ℕ) (n : ℕ) :
    P v n + ∑ c ∈ range n, u c * R v u (n - 1 - c)
      = P u n + ∑ c ∈ range n, v c * R v u (n - 1 - c) := by
  have h := key (G v) (G u) (W v) (W u) (G_eq v) (G_eq u)
  have h' := congrArg (coeff n) h
  rw [map_add, map_add, coeff_W_mul, coeff_W_mul] at h'
  simpa [G, coeff_mk, R] using h'

end PowerSeries

/-- Summation by parts, in the form needed. -/
lemma abel (d r : ℕ → ℤ) (hr : ∀ c, r (c + 1) ≤ r c) :
    ∀ n : ℕ, (∀ k ≤ n, 0 ≤ ∑ c ∈ range k, d c) →
      ∀ ρ : ℤ, (∀ c < n, ρ ≤ r c) → ρ * ∑ c ∈ range n, d c ≤ ∑ c ∈ range n, d c * r c := by
  have hanti : Antitone r := antitone_nat_of_succ_le hr
  intro n
  induction n with
  | zero => intro _ ρ _; simp
  | succ n ih =>
    intro hD ρ hρ
    have ih' := ih (fun k hk => hD k (Nat.le_succ_of_le hk)) (r n)
      (fun c hc => hanti (Nat.le_of_lt hc))
    have h1 : ρ * ∑ c ∈ range (n + 1), d c ≤ r n * ∑ c ∈ range (n + 1), d c :=
      mul_le_mul_of_nonneg_right (hρ n (Nat.lt_succ_self n)) (hD (n + 1) le_rfl)
    rw [Finset.sum_range_succ] at h1 ⊢
    rw [Finset.sum_range_succ]
    nlinarith [ih', h1]

/-- **Comparison lemma.** If the partial sums of `v` dominate those of `u` (up to `n`)
and `u 0 ≥ 1`, then `P u n ≤ P v n`. -/
theorem P_le_of_partial_sums (u v : ℕ → ℕ) (n : ℕ) (hu : 1 ≤ u 0)
    (h : ∀ k ≤ n, ∑ j ∈ range k, u j ≤ ∑ j ∈ range k, v j) : P u n ≤ P v n := by
  have hid := P_identity v u n
  have hRm := R_mono v u hu
  have habel := abel (fun c => (v c : ℤ) - u c) (fun c => (R v u (n - 1 - c) : ℤ))
    (fun c => by
      have : R v u (n - 1 - (c + 1)) ≤ R v u (n - 1 - c) := hRm (by omega)
      exact_mod_cast this)
    n
    (fun k hk => by
      have := h k hk
      rw [Finset.sum_sub_distrib]
      have h2 : ((∑ j ∈ range k, u j : ℕ) : ℤ) ≤ ((∑ j ∈ range k, v j : ℕ) : ℤ) := by
        exact_mod_cast this
      push_cast at h2
      linarith)
    0
    (fun c _ => by positivity)
  have h3 : (∑ c ∈ range n, ((v c : ℤ) - u c) * (R v u (n - 1 - c) : ℤ))
      = ((∑ c ∈ range n, v c * R v u (n - 1 - c) : ℕ) : ℤ)
        - ((∑ c ∈ range n, u c * R v u (n - 1 - c) : ℕ) : ℤ) := by
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [h3] at habel
  have hid' : ((P v n + ∑ c ∈ range n, u c * R v u (n - 1 - c) : ℕ) : ℤ)
      = ((P u n + ∑ c ∈ range n, v c * R v u (n - 1 - c) : ℕ) : ℤ) := by
    exact_mod_cast hid
  push_cast at hid' habel
  have : (P u n : ℤ) ≤ (P v n : ℤ) := by linarith
  exact_mod_cast this

/-! ## 3. The two special weight sequences -/

/-- The weights of the claimed minimiser: `2, 3, 4, ...`. -/
def u (j : ℕ) : ℕ := j + 2

/-- `U n = P u n`; this is OEIS A003480 (proved below). -/
def U (n : ℕ) : ℕ := P u n

lemma U_refl (k : ℕ) : U (k + 1) = ∑ i ∈ range (k + 1), (k - i + 2) * U i := by
  unfold U
  rw [P_succ, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.1 hj
  have e1 : k + 1 - 1 - j = k - j := by omega
  have e2 : k - (k - j) = j := by omega
  simp only [u, e1, e2]

lemma U_step (k : ℕ) : U (k + 2) = 3 * U (k + 1) + ∑ i ∈ range (k + 1), U i := by
  have h1 : U (k + 2) = ∑ i ∈ range (k + 1 + 1), (k + 1 - i + 2) * U i := U_refl (k + 1)
  have h0 := U_refl k
  rw [Finset.sum_range_succ] at h1
  have h2 : ∑ i ∈ range (k + 1), (k + 1 - i + 2) * U i
      = ∑ i ∈ range (k + 1), (k - i + 2) * U i + ∑ i ∈ range (k + 1), U i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.1 hi
    have e : k + 1 - i + 2 = (k - i + 2) + 1 := by omega
    rw [e]; ring
  have e3 : k + 1 - (k + 1) + 2 = 2 := by omega
  rw [h2, e3, ← h0] at h1
  omega

lemma U_zero : U 0 = 1 := by simp [U]
lemma U_one : U 1 = 2 := by simp [U, P_succ, u]
lemma U_two : U 2 = 7 := by
  have := U_step 0
  simp [U_one, U_zero] at this
  omega

/-- The A003480 recurrence, written without subtraction. -/
lemma U_rec (k : ℕ) : U (k + 3) + 2 * U (k + 1) = 4 * U (k + 2) := by
  have h1 : U (k + 3) = 3 * U (k + 2) + ∑ i ∈ range (k + 1 + 1), U i := U_step (k + 1)
  have h0 := U_step k
  rw [Finset.sum_range_succ] at h1
  omega

lemma U_three : U 3 = 24 := by
  have := U_rec 0
  simp [U_one, U_two] at this
  omega

lemma U_le_four_mul (k : ℕ) : U (k + 1) ≤ 4 * U k := by
  rcases k with _ | _ | k
  · simp [U_one, U_zero]
  · simp [U_one, U_two]
  · have := U_rec k
    change U (k + 3) ≤ 4 * U (k + 2)
    omega

/-- Lower-bound weights for the case `s ≥ 2`, `a 0 = 1`: `1, 6, 12, 24, ...`. -/
def v (j : ℕ) : ℕ := if j = 0 then 1 else 3 * 2 ^ j

/-- `L n = P v n`. -/
def L (n : ℕ) : ℕ := P v n

/-- Helper sum for `L`. -/
def Q (k : ℕ) : ℕ := ∑ j ∈ range k, 3 * 2 ^ (j + 1) * L (k - (j + 1))

lemma L_succ (k : ℕ) : L (k + 1) = L k + Q k := by
  simp only [L, Q]
  rw [P_succ, Finset.sum_range_succ']
  have e : ∑ j ∈ range k, v (j + 1) * P v (k - (j + 1))
      = ∑ j ∈ range k, 3 * 2 ^ (j + 1) * P v (k - (j + 1)) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [v]
  have e0 : v 0 * P v (k - 0) = P v k := by simp [v]
  rw [e, e0, add_comm]

lemma Q_succ (k : ℕ) : Q (k + 1) = 6 * L k + 2 * Q k := by
  unfold Q
  rw [Finset.sum_range_succ', Finset.mul_sum]
  have e : ∑ j ∈ range k, 3 * 2 ^ (j + 1 + 1) * L (k + 1 - (j + 1 + 1))
      = ∑ j ∈ range k, 2 * (3 * 2 ^ (j + 1) * L (k - (j + 1))) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    have e1 : k + 1 - (j + 1 + 1) = k - (j + 1) := by omega
    rw [e1]; ring
  rw [e]
  simp
  ring

lemma L_zero : L 0 = 1 := by simp [L]
lemma L_one : L 1 = 1 := by
  have := L_succ 0
  simp [Q, L_zero] at this
  exact this

lemma L_rec (k : ℕ) : L (k + 2) = 3 * L (k + 1) + 4 * L k := by
  have h1 : L (k + 2) = L (k + 1) + Q (k + 1) := L_succ (k + 1)
  have h0 := L_succ k
  have h2 := Q_succ k
  omega

lemma L_two : L 2 = 7 := by
  have := L_rec 0
  simp [L_one, L_zero] at this
  exact this

lemma L_three : L 3 = 25 := by
  have := L_rec 1
  simp [L_one, L_two] at this
  exact this

lemma U_le_L_aux (m : ℕ) : U (m + 2) ≤ L (m + 2) ∧ U (m + 3) ≤ L (m + 3) := by
  induction m with
  | zero => simp [U_two, L_two, U_three, L_three]
  | succ m ih =>
    refine ⟨ih.2, ?_⟩
    have h1 := L_rec (m + 2)
    have h2 := U_rec (m + 1)
    have h3 := U_le_four_mul (m + 2)
    obtain ⟨ih1, ih2⟩ := ih
    have e1 : m + 1 + 3 = m + 4 := by omega
    have e2 : m + 1 + 1 = m + 2 := by omega
    have e3 : m + 1 + 2 = m + 3 := by omega
    have e4 : m + 2 + 2 = m + 4 := by omega
    have e5 : m + 2 + 1 = m + 3 := by omega
    rw [e1, e2, e3] at h2
    rw [e4, e5] at h1
    rw [e5] at h3
    change U (m + 4) ≤ L (m + 4)
    omega

lemma U_le_L (n : ℕ) (hn : 2 ≤ n) : U n ≤ L n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact (U_le_L_aux m).1

/-! ## 4. Sums of distinct natural numbers -/

lemma sum_range_card_le_sum (S : Finset ℕ) : ∑ i ∈ range S.card, i ≤ ∑ x ∈ S, x := by
  induction' h : S.card with k ih generalizing S
  · simp
  · have hne : S.Nonempty := by
      rw [← Finset.card_pos]; omega
    set m := S.max' hne with hm
    have hmem : m ∈ S := S.max'_mem hne
    have hcard : (S.erase m).card = k := by
      rw [Finset.card_erase_of_mem hmem]; omega
    have h1 := ih (S.erase m) hcard
    have h2 : m + ∑ x ∈ S.erase m, x = ∑ x ∈ S, x := Finset.add_sum_erase S (fun x => x) hmem
    have h3 : k ≤ m := by
      have hsub : S ⊆ range (m + 1) := fun x hx =>
        Finset.mem_range.2 (Nat.lt_succ_of_le (S.le_max' x hx))
      have := Finset.card_le_card hsub
      rw [Finset.card_range] at this
      omega
    rw [Finset.sum_range_succ]
    omega

lemma sum_range_le_sum_of_injOn (f : ℕ → ℕ) (k : ℕ) (hf : Set.InjOn f (range k : Finset ℕ)) :
    ∑ j ∈ range k, j ≤ ∑ j ∈ range k, f j := by
  have h1 : ∑ x ∈ (range k).image f, x = ∑ j ∈ range k, f j :=
    Finset.sum_image (fun x hx y hy hxy => hf hx hy hxy)
  have h2 : ((range k).image f).card = k := by
    rw [Finset.card_image_of_injOn hf, Finset.card_range]
  have h3 := sum_range_card_le_sum ((range k).image f)
  rw [h2, h1] at h3
  exact h3

/-! ## 5. The lower bound for every arrangement -/

lemma add_two_le_two_pow (j : ℕ) (hj : 2 ≤ j) : j + 2 ≤ 2 ^ j := by
  induction j, hj using Nat.le_induction with
  | base => norm_num
  | succ j hj ih => rw [pow_succ]; omega

/-- **Lower bound.** For `n ≥ 2`, a positive entry `s` and distinct positive entries
`a 0, ..., a (n-1)`, all different from `s`, the value `P (a j * s^j) n` is at least `U n`. -/
theorem U_le_P (n : ℕ) (hn : 2 ≤ n) (s : ℕ) (a : ℕ → ℕ) (hs : 1 ≤ s)
    (ha : ∀ j < n, 1 ≤ a j) (has : ∀ j < n, a j ≠ s)
    (hinj : ∀ i < n, ∀ j < n, a i = a j → i = j) :
    U n ≤ P (fun j => a j * s ^ j) n := by
  rcases Nat.eq_or_lt_of_le hs with hs1 | hs2
  · -- Case s = 1: the weights are distinct integers ≥ 2.
    subst hs1
    refine P_le_of_partial_sums u _ n (by simp [u]) fun k hk => ?_
    have hinj' : Set.InjOn (fun j => a j - 2) (range k : Finset ℕ) := by
      intro i hi j hj hij
      have hi' : i < n := lt_of_lt_of_le (Finset.mem_range.1 hi) hk
      have hj' : j < n := lt_of_lt_of_le (Finset.mem_range.1 hj) hk
      have h1 := ha i hi'; have h2 := has i hi'
      have h3 := ha j hj'; have h4 := has j hj'
      have hij' : a i - 2 = a j - 2 := hij
      exact hinj i hi' j hj' (by omega)
    have h1 := sum_range_le_sum_of_injOn (fun j => a j - 2) k hinj'
    have h2 : ∑ j ∈ range k, u j = ∑ j ∈ range k, j + ∑ j ∈ range k, 2 := by
      rw [← Finset.sum_add_distrib]; rfl
    have h3 : ∑ j ∈ range k, a j * 1 ^ j = ∑ j ∈ range k, (a j - 2) + ∑ j ∈ range k, 2 := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj' : j < n := lt_of_lt_of_le (Finset.mem_range.1 hj) hk
      have h1 := ha j hj'; have h2 := has j hj'
      simp only [one_pow, mul_one]
      omega
    rw [h2, h3]
    omega
  · have hs2' : 2 ≤ s := hs2
    have h0n : 0 < n := by omega
    have h1n : 1 < n := by omega
    have ha0 := ha 0 h0n
    rcases Nat.eq_or_lt_of_le ha0 with ha01 | ha02
    · -- Case s ≥ 2 and a 0 = 1: compare with the weights 1, 6, 12, 24, ...
      have hvw : ∀ j < n, v j ≤ a j * s ^ j := by
        intro j hj
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · simp [v, ← ha01]
        · obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
          have haj := ha (i + 1) hj
          have hajs := has (i + 1) hj
          have haj0 : a (i + 1) ≠ a 0 := fun h => by
            have := hinj (i + 1) hj 0 h0n h
            omega
          have haj2 : 2 ≤ a (i + 1) := by omega
          simp only [v, Nat.succ_ne_zero, ite_false]
          rcases Nat.eq_or_lt_of_le hs2' with hs2eq | hs3
          · -- s = 2, so a (i+1) ≥ 3
            have haj3 : 3 ≤ a (i + 1) := by omega
            rw [← hs2eq]
            exact Nat.mul_le_mul_right _ haj3
          · -- s ≥ 3
            have hs3' : 3 ≤ s := hs3
            have hp : 3 ^ (i + 1) ≤ s ^ (i + 1) := Nat.pow_le_pow_left hs3' _
            have hq : 2 ^ i ≤ 3 ^ i := Nat.pow_le_pow_left (by norm_num) _
            calc 3 * 2 ^ (i + 1) = 6 * 2 ^ i := by ring
              _ ≤ 6 * 3 ^ i := Nat.mul_le_mul_left _ hq
              _ = 2 * 3 ^ (i + 1) := by ring
              _ ≤ a (i + 1) * s ^ (i + 1) := Nat.mul_le_mul haj2 hp
      have h1 : L n ≤ P (fun j => a j * s ^ j) n := by
        refine P_le_of_partial_sums v _ n (by simp [v]) fun k hk => ?_
        refine Finset.sum_le_sum fun j hj => ?_
        exact hvw j (lt_of_lt_of_le (Finset.mem_range.1 hj) hk)
      exact le_trans (U_le_L n hn) h1
    · -- Case s ≥ 2 and a 0 ≥ 2: the partial sums of the weights dominate those of 2, 3, 4, ...
      have ha02' : 2 ≤ a 0 := ha02
      have ha1 := ha 1 h1n
      have h01 : a 0 ≠ s := has 0 h0n
      have hw1 : s ≤ a 1 * s ^ 1 := by
        rw [pow_one]; exact Nat.le_mul_of_pos_left _ ha1
      have hwj : ∀ j, 2 ≤ j → j < n → u j ≤ a j * s ^ j := by
        intro j hj2 hjn
        have h1 := add_two_le_two_pow j hj2
        have h2 : 2 ^ j ≤ s ^ j := Nat.pow_le_pow_left hs2' _
        have h3 : s ^ j ≤ a j * s ^ j := Nat.le_mul_of_pos_left _ (ha j hjn)
        simp only [u]
        omega
      refine P_le_of_partial_sums u _ n (by simp [u]) fun k hk => ?_
      rcases k with _ | _ | k
      · simp
      · simp [u]; omega
      · rw [Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ',
          Finset.sum_range_succ']
        have hrest : ∑ j ∈ range k, u (j + 1 + 1) ≤ ∑ j ∈ range k, a (j + 1 + 1) * s ^ (j + 1 + 1) := by
          refine Finset.sum_le_sum fun j hj => ?_
          have := Finset.mem_range.1 hj
          exact hwj (j + 1 + 1) (by omega) (by omega)
        have hu0 : u 0 = 2 := rfl
        have hu1 : u (0 + 1) = 3 := rfl
        have hp0 : a 0 * s ^ 0 = a 0 := by simp
        have hw1' : s ≤ a (0 + 1) * s ^ (0 + 1) := hw1
        rw [hu0, hu1, hp0]
        omega

/-! ## 6. The permanent of a Hessenberg-Toeplitz matrix -/

section Permanent

open Matrix Equiv

/-- Expansion of the permanent along the first column. -/
theorem permanent_succ_column_zero {S : Type*} [CommSemiring S] {n : ℕ}
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) S) :
    A.permanent = ∑ i : Fin (n + 1), A i 0 * (A.submatrix i.succAbove Fin.succ).permanent := by
  rw [Matrix.permanent, ← (Perm.decomposeFin.symm).sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.permanent, Finset.mul_sum]
  induction p using Fin.cases with
  | zero =>
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Fin.prod_univ_succ]
    simp
  | succ i =>
    calc ∑ e : Perm (Fin n), ∏ j, A (Perm.decomposeFin.symm (i.succ, e) j) j
        = ∑ e : Perm (Fin n),
            A i.succ 0 * ∏ j : Fin n, A (i.succ.succAbove ((i.cycleRange * e) j)) j.succ := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Fin.prod_univ_succ]
          simp [Fin.succAbove_cycleRange]
      _ = ∑ e : Perm (Fin n), A i.succ 0 * ∏ j : Fin n, A (i.succ.succAbove (e j)) j.succ :=
          Equiv.sum_comp (Equiv.mulLeft i.cycleRange)
            (fun e => A i.succ 0 * ∏ j : Fin n, A (i.succ.succAbove (e j)) j.succ)
      _ = _ := by simp [Matrix.submatrix]

/-- The `n x n` Hessenberg-Toeplitz matrix with `s` on the subdiagonal and `a j` on the
`j`-th superdiagonal (`j = 0` is the main diagonal); zero below the subdiagonal. -/
def HT (n s : ℕ) (a : ℕ → ℕ) : Matrix (Fin n) (Fin n) ℕ :=
  Matrix.of fun i j =>
    if (j : ℕ) + 1 = (i : ℕ) then s else if (i : ℕ) ≤ (j : ℕ) then a ((j : ℕ) - (i : ℕ)) else 0

/-- Auxiliary matrix: like `HT`, but the first row is `a k, a (k+1), ...`. -/
def T (s : ℕ) (a : ℕ → ℕ) (k m : ℕ) : Matrix (Fin m) (Fin m) ℕ :=
  Matrix.of fun i j =>
    if (i : ℕ) = 0 then a (k + (j : ℕ)) else
      if (j : ℕ) + 1 = (i : ℕ) then s else if (i : ℕ) ≤ (j : ℕ) then a ((j : ℕ) - (i : ℕ)) else 0

lemma HT_eq_T (n s : ℕ) (a : ℕ → ℕ) : HT n s a = T s a 0 n := by
  ext i j
  simp only [HT, T, Matrix.of_apply]
  by_cases hi : (i : ℕ) = 0
  · simp [hi]
  · simp only [hi, ite_false]

lemma T_minor_zero (s : ℕ) (a : ℕ → ℕ) (k m : ℕ) :
    (T s a k (m + 1)).submatrix (Fin.succAbove 0) Fin.succ = T s a 0 m := by
  ext i j
  simp only [T, Matrix.submatrix_apply, Matrix.of_apply, Fin.succAbove_zero, Fin.val_succ]
  by_cases hi : (i : ℕ) = 0
  · simp [hi]
  · have e : (j : ℕ) + 1 - ((i : ℕ) + 1) = (j : ℕ) - (i : ℕ) := by omega
    simp [hi, e]

lemma T_minor_one (s : ℕ) (a : ℕ → ℕ) (k m : ℕ) :
    (T s a k (m + 2)).submatrix (Fin.succAbove 1) Fin.succ = T s a (k + 1) (m + 1) := by
  ext i j
  have h1 : (1 : Fin (m + 2)) = Fin.succ 0 := rfl
  rw [h1]
  induction i using Fin.cases with
  | zero =>
    simp only [T, Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_succAbove_zero, Fin.val_succ,
      Fin.val_zero, ite_true]
    congr 1
    omega
  | succ i =>
    simp only [T, Matrix.submatrix_apply, Matrix.of_apply, Fin.succ_succAbove_succ,
      Fin.succAbove_zero, Fin.val_succ]
    have e : (j : ℕ) + 1 - ((i : ℕ) + 1 + 1) = (j : ℕ) - ((i : ℕ) + 1) := by omega
    simp [e]

lemma permanent_T_one (s : ℕ) (a : ℕ → ℕ) (k : ℕ) : (T s a k 1).permanent = a k := by
  rw [permanent_succ_column_zero]
  simp [T, Matrix.permanent]

lemma permanent_T_succ_succ (s : ℕ) (a : ℕ → ℕ) (k m : ℕ) :
    (T s a k (m + 2)).permanent
      = a k * (T s a 0 (m + 1)).permanent + s * (T s a (k + 1) (m + 1)).permanent := by
  rw [permanent_succ_column_zero, Fin.sum_univ_succ, Fin.sum_univ_succ]
  have h1 : (Fin.succ 0 : Fin (m + 2)) = 1 := rfl
  rw [h1, T_minor_zero, T_minor_one]
  have e0 : T s a k (m + 2) 0 0 = a k := by simp [T]
  have e1 : T s a k (m + 2) 1 0 = s := by simp [T]
  have e2 : ∀ i : Fin m, T s a k (m + 2) i.succ.succ 0 = 0 := by
    intro i; simp [T]
  simp [e0, e1, e2]

/-- The permanent of the auxiliary matrix, in terms of `P`. -/
lemma permanent_T (s : ℕ) (a : ℕ → ℕ) (m : ℕ) :
    ∀ k, (T s a k (m + 1)).permanent
      = ∑ c ∈ range (m + 1), a (k + c) * s ^ c * P (fun j => a j * s ^ j) (m - c) := by
  induction m with
  | zero => intro k; simp [T]
  | succ m ih =>
    intro k
    have h0 : (T s a 0 (m + 1)).permanent = P (fun j => a j * s ^ j) (m + 1) := by
      rw [ih 0, P_succ]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp
    rw [permanent_T_succ_succ, h0, ih (k + 1), Finset.mul_sum]
    conv_rhs => rw [Finset.sum_range_succ']
    have e : ∑ c ∈ range (m + 1), s * (a (k + 1 + c) * s ^ c * P (fun j => a j * s ^ j) (m - c))
        = ∑ c ∈ range (m + 1),
            a (k + (c + 1)) * s ^ (c + 1) * P (fun j => a j * s ^ j) (m + 1 - (c + 1)) := by
      refine Finset.sum_congr rfl fun c _ => ?_
      have e1 : k + 1 + c = k + (c + 1) := by omega
      have e2 : m + 1 - (c + 1) = m - c := by omega
      rw [e1, e2]; ring
    have e0 : a (k + 0) * s ^ 0 * P (fun j => a j * s ^ j) (m + 1 - 0)
        = a k * P (fun j => a j * s ^ j) (m + 1) := by simp
    rw [e, e0]
    exact add_comm _ _

/-- **Fact 0.** The permanent of the Hessenberg-Toeplitz matrix is `P (a j * s^j) n`. -/
theorem permanent_HT (n s : ℕ) (a : ℕ → ℕ) :
    (HT n s a).permanent = P (fun j => a j * s ^ j) n := by
  rw [HT_eq_T]
  cases n with
  | zero => simp [Matrix.permanent]
  | succ m =>
    rw [permanent_T, P_succ]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp

end Permanent

/-! ## 7. The theorem -/

/-- The entries chosen by a permutation `σ` of the positions `0, ..., n`:
position `n` is the subdiagonal entry, position `j < n` is the `j`-th superdiagonal entry;
the entry at a position `p` is `σ p + 1`, so the entries are exactly `1, ..., n + 1`. -/
def sub (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) : ℕ := (σ (Fin.last n) : ℕ) + 1

/-- See `sub`. -/
def diag (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) (j : ℕ) : ℕ :=
  if h : j < n then (σ ⟨j, Nat.lt_succ_of_lt h⟩ : ℕ) + 1 else 0

/-- The Hessenberg-Toeplitz matrix filled with `1, ..., n + 1` according to `σ`. -/
def M (n : ℕ) (σ : Equiv.Perm (Fin (n + 1))) : Matrix (Fin n) (Fin n) ℕ :=
  HT n (sub n σ) (diag n σ)

/-- The set of permanents of all `n x n` Hessenberg-Toeplitz matrices using `1, ..., n + 1`. -/
def perms (n : ℕ) : Set ℕ := {p | ∃ σ : Equiv.Perm (Fin (n + 1)), p = (M n σ).permanent}

/-- OEIS A003480: 1, 2, 7, 24, 82, 280, ... -/
def A003480 : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 7
  | n + 3 => 4 * A003480 (n + 2) - 2 * A003480 (n + 1)

lemma A003480_eq_U (n : ℕ) : A003480 n = U n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [A003480, U_zero]
    | 1 => simp [A003480, U_one]
    | 2 => simp [A003480, U_two]
    | n + 3 =>
      have h := U_rec n
      rw [A003480, ih (n + 2) (by omega), ih (n + 1) (by omega)]
      omega

/-- The A003480 recurrence without subtraction. -/
lemma A003480_rec (n : ℕ) : A003480 (n + 3) + 2 * A003480 (n + 1) = 4 * A003480 (n + 2) := by
  simp only [A003480_eq_U]; exact U_rec n

theorem lower_bound (n : ℕ) (hn : 2 ≤ n) (σ : Equiv.Perm (Fin (n + 1))) :
    A003480 n ≤ (M n σ).permanent := by
  rw [M, permanent_HT, A003480_eq_U]
  refine U_le_P n hn (sub n σ) (diag n σ) (by simp [sub]) ?_ ?_ ?_
  · intro j hj; simp [diag, hj]
  · intro j hj h
    simp only [diag, hj, ↓reduceDIte, sub] at h
    have h' : σ ⟨j, Nat.lt_succ_of_lt hj⟩ = σ (Fin.last n) := Fin.ext (by omega)
    have h'' := σ.injective h'
    have := congrArg Fin.val h''
    simp at this
    omega
  · intro i hi j hj h
    simp only [diag, hi, hj, ↓reduceDIte] at h
    have h' : σ ⟨i, Nat.lt_succ_of_lt hi⟩ = σ ⟨j, Nat.lt_succ_of_lt hj⟩ := Fin.ext (by omega)
    have h'' := σ.injective h'
    exact congrArg Fin.val h''

theorem attained (n : ℕ) (hn : 2 ≤ n) : (M n (finRotate (n + 1))).permanent = A003480 n := by
  rw [M, permanent_HT, A003480_eq_U]
  have hsub : sub n (finRotate (n + 1)) = 1 := by simp [sub]
  have hdiag : ∀ j < n, diag n (finRotate (n + 1)) j = j + 2 := by
    intro j hj
    simp only [diag, hj, ↓reduceDIte]
    rw [finRotate_of_lt hj]
  rw [hsub]
  have hsum : ∀ k ≤ n, ∑ j ∈ range k, diag n (finRotate (n + 1)) j * 1 ^ j = ∑ j ∈ range k, u j := by
    intro k hk
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [hdiag j (lt_of_lt_of_le (Finset.mem_range.1 hj) hk)]
    simp [u]
  refine le_antisymm ?_ ?_
  · refine P_le_of_partial_sums _ u n ?_ fun k hk => (hsum k hk).le
    simp [hdiag 0 (by omega)]
  · exact P_le_of_partial_sums u _ n (by simp [u]) fun k hk => (hsum k hk).ge

/-- **Main theorem (OEIS A403329).** For every `n ≥ 2`, the minimum permanent of an `n x n`
Hessenberg-Toeplitz matrix using the integers `1, ..., n + 1` is `A003480 n`. -/
theorem minimum_permanent (n : ℕ) (hn : 2 ≤ n) : IsLeast (perms n) (A003480 n) := by
  refine ⟨⟨finRotate (n + 1), (attained n hn).symm⟩, ?_⟩
  rintro p ⟨σ, rfl⟩
  exact lower_bound n hn σ

/-- **Corollary (the conjectured recurrence).** If `a n` is the minimum permanent for every `n`,
then `a n + 2 a (n-2) = 4 a (n-1)`, i.e. `a n = 4 a (n-1) - 2 a (n-2)`, for all `n ≥ 4`. -/
theorem recurrence (a : ℕ → ℕ) (ha : ∀ n, IsLeast (perms n) (a n)) (n : ℕ) (hn : 4 ≤ n) :
    a n + 2 * a (n - 2) = 4 * a (n - 1) := by
  have key : ∀ m, 2 ≤ m → a m = A003480 m := fun m hm =>
    (ha m).unique (minimum_permanent m hm)
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 4 := ⟨n - 4, by omega⟩
  have e1 : k + 4 - 2 = k + 2 := by omega
  have e2 : k + 4 - 1 = k + 3 := by omega
  rw [e1, e2, key (k + 4) (by omega), key (k + 2) (by omega), key (k + 3) (by omega)]
  exact A003480_rec (k + 1)

/-- The same corollary over the integers, in the form stated in the OEIS. -/
theorem recurrence_int (a : ℕ → ℕ) (ha : ∀ n, IsLeast (perms n) (a n)) (n : ℕ) (hn : 4 ≤ n) :
    (a n : ℤ) = 4 * (a (n - 1) : ℤ) - 2 * (a (n - 2) : ℤ) := by
  have h := recurrence a ha n hn
  have h' : ((a n + 2 * a (n - 2) : ℕ) : ℤ) = ((4 * a (n - 1) : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at h'
  linarith

/-! ## 8. The small cases, to match the published data `1, 1, 7, 24, 82, ...` -/

theorem a_zero : IsLeast (perms 0) 1 := by
  refine ⟨⟨1, by simp [M, permanent_HT]⟩, ?_⟩
  rintro p ⟨σ, rfl⟩
  simp [M, permanent_HT]

theorem a_one : IsLeast (perms 1) 1 := by
  refine ⟨⟨1, by simp [M, HT, diag]⟩, ?_⟩
  rintro p ⟨σ, rfl⟩
  simp [M, HT, diag]

theorem a_two : IsLeast (perms 2) 7 := minimum_permanent 2 le_rfl
theorem a_three : IsLeast (perms 3) 24 := by
  have := minimum_permanent 3 (by norm_num)
  rwa [A003480_eq_U, U_three] at this

end A403329
