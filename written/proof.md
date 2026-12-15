# A403329: the minimum permanent equals A003480(n) for every n >= 2

Status: revision 2, 2026-12-11. Checked by three independent passes (see the last section).
Formally verified in Lean 4 with Mathlib on 2026-12-12 (`../A403329/Basic.lean`, no `sorry`,
axioms `propext`, `Classical.choice`, `Quot.sound` only). The Lean proof uses the argument of
`independent-proof.md` for the case s >= 2, a_0 >= 2, and a subtraction-free power series
identity in place of the derivative in Lemma B.
A note pointing to this proof was submitted to the OEIS entry on 2026-12-15 and is awaiting
editor review. Not yet read by a human mathematician; the Lean file is the
authority, and this text is the human-readable companion.

## Statement

For n >= 2, let H(n) be the set of n X n upper Hessenberg-Toeplitz matrices M whose n+1
diagonals carry the integers 1, 2, ..., n+1, each used exactly once:

- subdiagonal: M[i+1][i] = s
- main diagonal and superdiagonals: M[i][i+j] = a_j for j = 0, 1, ..., n-1
- every other entry is 0
- (s, a_0, a_1, ..., a_(n-1)) is a permutation of (1, 2, ..., n+1).

This is exactly the family in the OEIS definition of A403329. In the reference Mathematica
code, ToeplitzMatrix[{pi[[n]], pi[[n+1]], 0, ..., 0}, {pi[[n]], pi[[n-1]], ..., pi[[1]]}] has
first column (pi[[n]], pi[[n+1]], 0, ..., 0) and first row (pi[[n]], pi[[n-1]], ..., pi[[1]]),
so s = pi[[n+1]] and a_j = pi[[n-j]] for j = 0, ..., n-1, and pi runs over all permutations
of 1..n+1. (The lower Hessenberg form is the transpose and has the same permanent.)

Let U_n be OEIS A003480: U_0 = 1, U_1 = 2, U_2 = 7, U_n = 4 U_(n-1) - 2 U_(n-2) for n >= 3.

**Fact U.** sum_{n>=0} U_n x^n = 1 / (1 - sum_{c>=1} (c+1) x^c). Consequently U_n is the sum,
over all compositions (c_1, ..., c_m) of n, of (c_1 + 1)(c_2 + 1)...(c_m + 1), and so U_n > 0.

Proof. sum_{c>=1} (c+1) x^c = (2x - x^2)/(1-x)^2, hence
1/(1 - sum_{c>=1} (c+1) x^c) = (1-x)^2 / ((1-x)^2 - 2x + x^2) = (1-x)^2 / (1 - 4x + 2x^2).
Writing g_n for the coefficients of this series, the denominator gives
g_n = 4 g_(n-1) - 2 g_(n-2) for n >= 3, and expanding gives g_0, g_1, g_2 = 1, 2, 7. These are the defining data of A003480 (the
same generating function is listed in the A003480 entry). QED

**Theorem.** For every n >= 2, min over M in H(n) of per(M) equals U_n, and it is attained by
s = 1, a_j = j + 2 (first row 2, 3, ..., n+1; subdiagonal 1).

**Corollary.** A403329(n) = A003480(n) for all n >= 2. In particular
A403329(n) = 4 A403329(n-1) - 2 A403329(n-2) for all n >= 4, which is the conjecture recorded
in the OEIS draft history of A403329 on 2026-12-10 (checked there for 4 <= n <= 15).
(The recurrence cannot start earlier: A403329(1) = 1 while A003480(1) = 2.)

## Notation

Write b_c = a_(c-1) for c = 1, ..., n, and w(c) = b_c s^(c-1).

**Fact 0 (permanent as a sum over compositions).**
per(M) = P_n, where P_0 = 1 and P_k = sum_{c=1}^{k} w(c) P_(k-c).
Equivalently P_n = sum over compositions (c_1, ..., c_m) of n of w(c_1) w(c_2) ... w(c_m),
and sum_k P_k x^k = 1 / (1 - W(x)) with W(x) = sum_{c=1}^{n} w(c) x^c.

Proof. Row i of M is zero in columns j < i - 1, so column j can only be covered by rows
1, ..., j+1. Take a permutation with nonzero product and suppose row 1 takes column c.
Column 1 can only be covered by rows 1 and 2; row 1 is used elsewhere when c > 1, so row 2
takes column 1. Column 2 can only be covered by rows 1, 2, 3, of which 1 and 2 are used, so
row 3 takes column 2; and so on up to row c taking column c-1. These c rows contribute
a_(c-1) s^(c-1) = w(c). The remaining rows and columns c+1, ..., n form the matrix of the same
shape of size n - c. Summing over c gives the recurrence, and unrolling it gives the sum over
compositions. QED

All w(c) are positive, so P_n is a polynomial with nonnegative coefficients in the w(c):
lowering any w(c) cannot raise P_n (**monotonicity**).

## Step B: the case s = 1

Here w(c) = b_c and (b_1, ..., b_n) is a permutation of (2, 3, ..., n+1).
Let b* be the increasing arrangement, b*_c = c + 1.

**Lemma B.** P_n(b) >= P_n(b*).

Proof. For real weights b = (b_1..b_n) put P(x) = 1/(1 - W(x)), Q(x) = P(x)^2, and write
P_k, Q_k for their coefficients. Then dP/db_c = x^c / (1 - W)^2, so

  dP_n / db_c = Q_(n-c),  where Q_t = sum_{k=0}^{t} P_k P_(t-k).

Claim: if all b_c >= 0 and b_1 >= 1 then P_k >= P_(k-1) >= 0 for k >= 1, and
Q_t >= Q_(t-1) for t >= 1.
Indeed P_k = sum_{c=1}^{k} b_c P_(k-c) >= b_1 P_(k-1) >= P_(k-1), and
Q_t - Q_(t-1) = P_t P_0 + sum_{k=0}^{t-1} P_k (P_(t-k) - P_(t-1-k)) >= 0.
(Both hypotheses are needed: the claim fails for b = (1/4) and for b = (1, -5).)

Now let b(t) = (1-t) b + t b*, 0 <= t <= 1, and f(t) = P_n(b(t)), a polynomial in t. Every
coordinate of b(t) is >= 2, so the claim applies along the whole segment. With
D_c = b*_c - b_c and S_k = D_1 + ... + D_k, the chain rule gives

  f'(t) = sum_{c=1}^{n} D_c Q_(n-c)
        = sum_{k=1}^{n-1} S_k (Q_(n-k) - Q_(n-k-1)) + S_n Q_0      (Abel summation),

where the Q are evaluated at b(t). S_n = 0 because b and b* have the same entries. For k < n,
S_k <= 0 because b*_1 + ... + b*_k is the sum of the k smallest elements of {2..n+1} while
b_1 + ... + b_k is a sum of k distinct elements of that set. Each difference
Q_(n-k) - Q_(n-k-1) is >= 0. Hence f'(t) <= 0 on [0,1] and P_n(b*) = f(1) <= f(0) = P_n(b). QED

Remark. The same argument shows more: if u, v are weight vectors with all entries >= 0,
first entries >= 1, and every partial sum of v at least the matching partial sum of u, then
P_n(v) >= P_n(u). The condition "first entry >= 1" cannot be dropped: with n = 2 the
increasing vector (0, 3/4) gives 3/4 while (3/4, 0) gives 9/16.

With s = 1 and b* the generating function is 1/(1 - sum_{c=1}^{n} (c+1) x^c), whose
coefficient of x^n equals that of 1/(1 - sum_{c>=1} (c+1) x^c) (terms x^c with c > n cannot
contribute to x^n), namely U_n by Fact U. So for s = 1 the minimum is U_n, attained at b*.

## Step A: the case s >= 2

The integer 1 is then one of the b_c.

**Case A1: b_c = 1 for some c >= 2.** Swap the values of s and b_c: new s' = 1, b'_c = s,
other entries unchanged. This is again a matrix in H(n). Its weights are w'(c) = s and
w'(d) = b_d for d != c, while the old weights were w(c) = s^(c-1) >= s (as c >= 2) and
w(d) = b_d s^(d-1) >= b_d. So every weight went down or stayed equal, and by monotonicity
P'_n <= P_n. By Step B, P'_n >= U_n. Hence P_n >= U_n.

**Case A2: b_1 = 1.** Then w(1) = 1 and, for 2 <= c <= n, w(c) = b_c s^(c-1) >= 3 * 2^(c-1):
if s = 2 then b_c >= 3; if s >= 3 then b_c >= 2 and 2 * 3^(c-1) >= 3 * 2^(c-1) for c >= 2.
By monotonicity P_n >= L_n, where

  sum L_k x^k = 1 / (1 - x - sum_{c>=2} 3 * 2^(c-1) x^c) = (1 - 2x) / ((1 - 4x)(1 + x)),

so L_k = (2 * 4^k + 3 (-1)^k) / 5. (Truncating the weight series at c = n does not change
the coefficient of x^n.)
L_2 = 7 = U_2. For n >= 3: U_(n-2) > 0 by Fact U, so U_n = 4 U_(n-1) - 2 U_(n-2) <= 4 U_(n-1),
and by induction from U_3 = 24, U_n <= 24 * 4^(n-3). On the other side
L_n >= (2 * 4^n - 3)/5 = (128 * 4^(n-3) - 3)/5 >= 25 * 4^(n-3). Hence L_n > U_n for n >= 3.
So P_n >= U_n in Case A2 as well.

## Conclusion

The three cases s = 1, (s >= 2 and the 1 off the main diagonal), (s >= 2 and the 1 on the main
diagonal) cover every matrix in H(n). Each has per(M) >= U_n, and s = 1, a_j = j + 2 attains
U_n. QED

Remarks on ties (not needed for the theorem). For n = 2 the value 7 is reached by four
arrangements (s; a_0, a_1): (1; 2, 3), (2; 1, 3), (3; 1, 2), (3; 2, 1). For 3 <= n <= 12 full
enumeration finds exactly one minimizer, the one in the theorem. Uniqueness for all n >= 3 is
not claimed here.

## Independent checks (evidence that the write-up is right; the proof above stands alone)

1. Independent proof (file independent-proof.md). A second prover, given only the definition
   and the conjecture and no access to this file, returned a complete proof. It uses the same derivative-and-partial-sums
   lemma (the Remark after Lemma B) and treats s >= 2 with the 1 off the main diagonal directly:
   for a_0 >= 2 the partial sums of w dominate those of (2, 3, 4, ...), since the first is
   a_0 >= 2, the first two give a_0 + s a_1 >= 5, and the first k >= 3 give at least
   a_0 + 2(a_1 + ... + a_(k-1)) >= k(k+1)/2 + (k-1)k/2 = k^2 >= k(k+3)/2.
2. Independent recount (folder independent/). Written without access to this file or to
   hess_bb.py. Program A builds every explicit matrix and applies a generic permanent routine
   (Ryser), all (n+1)! arrangements, n = 2..9. Program B enumerates all (n+1)! arrangements
   with the recurrence, n = 2..12 (13! arrangements at n = 12), in double-precision numbers,
   which are exact below 2^53; the arrangements at n = 12 whose permanent reaches 2^53 are
   flagged and cannot be the minimum, because rounding is monotone. A and B agree for n = 2..9.
   The minima are 7, 24, 82, 280, 956, 3264, 11144, 38048, 129904, 443520, 1514272, equal to
   A003480(n), and reproduce the published terms a(2..10).
3. Hostile referee pass (folder audit/). Every step checked by hand and by exact-arithmetic
   tests, including: Fact 0 against generic permanents for every arrangement, n = 2..9; the
   theorem by full enumeration, n = 2..10; the derivative identity at random rational points;
   f'(t) <= 0 for every permutation, n = 2..8; Case A1 and A2 for every arrangement up to n = 8;
   L_n > U_n for n = 3..200. Verdict: no mathematical error; wording fixes requested, all made
   in this revision.
4. hess_bb.py (this folder). Exact integers; a(0) and a(1) are fixed by the definition and not
   computed; its pruning relies on the monotonicity stated above, so it is supporting evidence
   only. It returns A003480(n) for every n from 2 to 40.
