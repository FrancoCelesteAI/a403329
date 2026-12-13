# Independent proof of the A403329 conjecture (second prover, worked blind)

Recorded 2026-12-11. This prover was given only the definition and the conjecture. It had no
access to proof.md or to any program in this folder. Its report is kept here as returned,
lightly formatted.

VERDICT: PROVED. a(n) = U_n for all n >= 2, hence a(n) = 4a(n-1) - 2a(n-2) for n >= 4.

Notation: w(c) = a_(c-1) s^(c-1) for c = 1..n. P_m = permanent of the m X m matrix of the
same form, P_0 = 1.

1. Permanent formula. Row i is nonzero only in columns j >= i-1, so column j can only be
   covered by rows <= j+1. If row 1 picks column c, then column 1 must be covered by row 2,
   column 2 by row 3, ..., column c-1 by row c (each forced, since earlier rows are used).
   That contributes a_(c-1) s^(c-1), and rows/columns c+1..n form the same matrix of size n-c.
   So P_n = Sum_{c=1..n} w(c) P_(n-c): P_n is the sum over compositions of n of the product of
   w(part). It is a polynomial in the w(c) with nonnegative coefficients, so nondecreasing in
   each w(c) >= 0.

2. Reference. u(c) = c+1 (s=1, a_k = k+2, admissible) gives U_n, generating function
   (1-x)^2/(1-4x+2x^2), so U_n = 4U_(n-1) - 2U_(n-2) for n >= 3, U_0..U_2 = 1, 2, 7.
   So a(n) <= U_n.

3. Derivative. dP_n/dw(c) = Q_(n-c), Q_m = Sum_{k=0..m} P_k P_(m-k): marking one part c splits
   a composition into a composition of k and one of n-c-k.

4. Monotonicity. If all w >= 0 and w(1) >= 1 then P_(k+1) >= w(1) P_k >= P_k, hence
   Q_(m+1) - Q_m = P_(m+1) + Sum_{k<=m} P_k (P_(m+1-k) - P_(m-k)) >= 0.

5. Lemma A. Let u, v >= 0 with u(1), v(1) >= 1 and D_k = Sum_{c<=k} (v(c) - u(c)) >= 0 for
   k = 1..n. Then P_n(v) >= P_n(u). Proof: on the segment w_t = u + t(v-u), steps 3-4 apply,
   and by Abel summation
   d/dt P_n(w_t) = Sum_{c=1..n-1} D_c (Q_(n-c) - Q_(n-c-1)) + D_n Q_0 >= 0.

6. Case s = 1. The a's permute 2..n+1; any k distinct such values sum to at least
   2+...+(k+1). Lemma A gives P_n >= U_n.

7. Case s >= 2, a_0 >= 2. Partial sums of w dominate those of u (k(k+3)/2).
   k=1: a_0 >= 2. k=2: a_0 + s a_1; if a_1 >= 2 it is >= 6; if a_1 = 1 then a_0, s are
   distinct and >= 2, so >= 5. k >= 3: Sum >= a_0 + 2(a_1+...+a_(k-1))
   >= k(k+1)/2 + (k-1)k/2 = k^2 >= k(k+3)/2. Lemma A gives P_n >= U_n.

8. Case s >= 2, a_0 = 1. w(1) = 1 and for c >= 2, w(c) >= 3*2^(c-1) (s=2 forces a >= 3;
   s >= 3 gives 2*3^(c-1) >= 3*2^(c-1)). By step 1, P_n >= V_n, where V uses weights
   1, 6, 12, 24, ...: generating function (1-2x)/((1-4x)(1+x)), V_n = (2*4^n + 3(-1)^n)/5,
   so V_n = 4V_(n-1) + 3(-1)^n. V_2 = 7 = U_2. For n >= 3, by induction
   V_n >= 4U_(n-1) - 3 > 4U_(n-1) - 4 >= 4U_(n-1) - 2U_(n-2) = U_n (U_(n-2) >= U_1 = 2).

9. Cases 6-8 cover every permutation, so the minimum is U_n.

Self-checks reported by the prover (exact integers or fractions), all passed:
- Step 1 against brute-force permanents: 280 random matrices, n <= 7.
- Exhaustive minimum over all (n+1)! matrices, n = 2..9: equals U_n. Unique minimizer for
  n = 3..9; n = 2 has four tied minimizers (value 7).
- Step 3: exact polynomial derivative, 500 random cases, n <= 9.
- Step 4: 300 random cases.
- Lemma A: 8,442 random rational pairs (n <= 9) plus 83,460 exhaustive integer pairs
  (n = 4, weights 0..4).
- Steps 6-8 inequalities: exhaustive over all permutations, n <= 8.
- U recurrence, V closed form, V_n > U_n: n <= 300.

Step 7 was re-checked by the referee on the second pass: correct in every case, tested on all
282,240 arrangements at n = 8 and all smaller n.
