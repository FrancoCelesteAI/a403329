# A403329: the minimum permanent of a Hessenberg-Toeplitz matrix

A proof, checked by the Lean 4 proof assistant, of a conjectured recurrence for
[OEIS A403329](https://oeis.org/A403329).

## The result

A403329 (Stefano Spezia, Dec 07 2026) is defined as: a(n) is the minimum permanent of an n x n
Hessenberg-Toeplitz matrix using the integers 1 to n + 1. The approved entry lists a(0) to
a(16), cross-references A003480, and records a conjecture by Fatih Sik, dated Dec 10 2026:

    a(n) = 4*a(n-1) - 2*a(n-2) for n >= 4,

verified there by computation for n <= 16. When this repository was first published on
2026-12-13, the conjecture and the terms a(11) to a(16) were in an edit still awaiting
approval. That edit was approved on 2026-12-14.

This repository proves the conjecture for every n. More precisely:

- **`A403329.minimum_permanent`**: for every n >= 2, a(n) = [A003480](https://oeis.org/A003480)(n).
  The minimum is attained with 1 on the subdiagonal and 2, 3, ..., n + 1 along the first row.
- **`A403329.recurrence`** and **`A403329.recurrence_int`**: a(n) = 4 a(n-1) - 2 a(n-2) for all
  n >= 4. These are stated for any sequence a whose value at each n is the minimum, so they do
  not depend on how the minimum is named.
- **`A403329.a_zero`, `a_one`, `a_two`, `a_three`**: a(0) = 1, a(1) = 1, a(2) = 7, a(3) = 24,
  matching the published data.

For n = 4 the minimizing matrix is

    2 3 4 5
    1 2 3 4
    0 1 2 3
    0 0 1 2

with permanent 82.

## Status

- The Lean file `A403329/Basic.lean` compiles against Mathlib with no `sorry`. Every theorem
  above depends only on the three standard axioms `propext`, `Classical.choice`, `Quot.sound`;
  `Check.lean` prints the axiom list for each one.
- The proof has not yet been read by a human mathematician. A note pointing to this
  repository was submitted to the OEIS entry on 2026-12-15 and is awaiting review by the OEIS
  editors; it is not part of the approved entry unless they accept it. Corrections and
  comments are welcome through the issue tracker.
- The claim is narrow: one conjecture on one sequence. It is new as far as the OEIS record
  shows: neither the approved entry nor its history page listed a proof when read on
  2026-12-13, and the approved entry still listed none on 2026-12-15.

## What you need to trust

Lean checks the proof. What a reader has to check by eye is that the statement says what the
OEIS entry says. That is six definitions, about 25 lines, in `A403329/Basic.lean`:

- `HT n s a` is the n x n matrix with `s` on the subdiagonal, `a j` on the j-th superdiagonal
  (j = 0 is the main diagonal) and 0 below the subdiagonal.
- `M n σ` fills it from a permutation σ of the n + 1 positions (the n superdiagonals, then the
  subdiagonal): position p receives the value σ p + 1. Every arrangement of 1, ..., n + 1
  arises exactly once.
- `perms n` is the set of permanents of all such matrices, using Mathlib's `Matrix.permanent`.
- `A003480` is defined by 1, 2, 7, then 4 a(n-1) - 2 a(n-2). Subtraction on Lean's natural
  numbers stops at zero, so `A003480_rec` proves the same rule with no subtraction, and
  `Check.lean` compares the values for n = 2, ..., 16 with the terms in the approved
  OEIS entry.
- The theorem is `IsLeast (perms n) (A003480 n)`: the value is attained, and nothing is smaller.

`Check.lean` also computes the minimum by brute force over every arrangement for n = 0, ..., 5,
straight from these definitions, and gets 1, 1, 7, 24, 82, 280, the published terms.

## Proof outline

1. `permanent_HT`: the permanent equals P(n), where P(0) = 1 and
   P(k+1) = sum over j <= k of a_j s^j P(k-j). This comes from expanding along the first column
   (`permanent_succ_column_zero`; a search of Mathlib at the pinned version did not turn up
   this expansion for permanents, so it is proved here).
2. `P_le_of_partial_sums`: if the partial sums of a weight sequence v dominate those of u, and
   u_0 >= 1, then P_u(n) <= P_v(n). Proved from the power series identity
   A + U(AB) = B + V(AB), where A = 1 + VA and B = 1 + UB, and summation by parts.
3. `U_le_P`: three cases (s = 1; s >= 2 and a_0 >= 2; s >= 2 and a_0 = 1) give the lower bound
   for every arrangement.
4. `U_rec`: the weights 2, 3, 4, ... give the A003480 recurrence.

A written version of the argument is in [`written/proof.md`](written/proof.md), and a second
proof written separately is in [`written/independent-proof.md`](written/independent-proof.md).
The scripts used to test the argument numerically before it was formalized are in
`written/audit` and `written/independent`. They are supporting material; the Lean file is the
authority.

## How to check it yourself

Requires [elan](https://github.com/leanprover/elan), the Lean version manager. The toolchain
(Lean 4.37.0-rc2) and Mathlib (tag v4.37.0-rc2) are pinned by `lean-toolchain` and
`lake-manifest.json`.

    git clone https://github.com/FrancoCelesteAI/a403329
    cd a403329
    lake exe cache get
    lake build
    lake env lean Check.lean

Expected output: the build succeeds; `Check.lean` prints
`depends on axioms: [propext, Classical.choice, Quot.sound]` for each of eight theorems (the seven above and `permanent_HT`),
then the brute-force minima `[some 1, some 1, some 7, some 24, some 82, some 280]`, then the
minimizing 4 x 4 matrix shown above, then the three theorem statements. The comparison with
the OEIS terms prints nothing when it passes. The project with Mathlib took about 7 GB of disk
when this was checked.

## How it was made

The problem was chosen and the work directed by Franco Celeste. The proof and its Lean
formalization were written with Claude, an AI model made by Anthropic. The "second prover" and
"referee" passes described in `written/proof.md` were also AI passes, not human reviews. No
step of the theorem rests on the AI's say-so: Lean's kernel checks every one.

## License

Apache License 2.0. See `LICENSE`.
