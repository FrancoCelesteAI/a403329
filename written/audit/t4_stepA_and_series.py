"""
Audit test 4.
(f) Case A1: every arrangement with s >= 2 and the 1 at position c >= 2, n = 2..NMAX:
    swap is in H(n), every weight goes down or stays, P' <= P, P' >= U_n.
    Case A2: every arrangement with b_1 = 1 (so s >= 2): weight bound, P_n >= L_n >= U_n,
    equality cases listed.
(g) weight bound w(c) >= 3*2^(c-1) for all n <= 80, s >= 2, c >= 2 and the smallest b_c allowed;
    L_k closed form vs three independent computations (k <= 200);
    truncation claims; A003480 generating function vs recurrence; L_n vs U_n to n = 200
    and both intermediate bounds.
Usage: python t4_stepA_and_series.py NMAX
"""
import itertools
import sys
import time
from fractions import Fraction as F


def U_list(N):
    U = [1, 2, 7]
    for n in range(3, N + 1):
        U.append(4 * U[-1] - 2 * U[-2])
    return U


def P_from_w(w, n):
    """w[c] for c=1..len(w)-1 ; coefficient list P_0..P_n of 1/(1 - sum w[c] x^c)."""
    P = [1]
    for k in range(1, n + 1):
        P.append(sum(w[c] * P[k - c] for c in range(1, min(k, len(w) - 1) + 1)))
    return P


def Pn(s, b):
    n = len(b)
    w = [None] + [b[c - 1] * s ** (c - 1) for c in range(1, n + 1)]
    return P_from_w(w, n)[n], w


def L_closed(k):
    v = 2 * 4 ** k + 3 * (-1) ** k
    assert v % 5 == 0
    return v // 5


def stepA(n):
    U = U_list(n)
    a1 = a2 = 0
    a1_eq = 0
    a1_min_gap = None
    a2_eq = []
    for arr in itertools.permutations(range(1, n + 2)):
        s, b = arr[0], arr[1:]
        if s == 1:
            continue
        c = b.index(1) + 1
        P, w = Pn(s, b)
        if c >= 2:
            a1 += 1
            b2 = list(b)
            b2[c - 1] = s
            s2 = 1
            assert sorted([s2] + b2) == list(range(1, n + 2)), "swap left H(n)"
            P2, w2 = Pn(s2, b2)
            assert w2[c] == s and w[c] == s ** (c - 1) and w[c] >= s
            for d in range(1, n + 1):
                assert w2[d] <= w[d], ("A1 WEIGHT WENT UP", arr, d)
                if d != c:
                    assert w2[d] == b[d - 1]
            assert P2 <= P, ("A1 MONOTONICITY FAILS", arr)
            assert P2 >= U[n], ("STEP B BOUND FAILS", arr)
            assert P >= U[n], ("THEOREM FAILS IN A1", arr)
            gap = P - U[n]
            a1_min_gap = gap if a1_min_gap is None else min(a1_min_gap, gap)
            if P == U[n]:
                a1_eq += 1
        else:
            a2 += 1
            assert w[1] == 1
            for cc in range(2, n + 1):
                assert w[cc] >= 3 * 2 ** (cc - 1), ("A2 WEIGHT BOUND FAILS", arr, cc)
            Ln = L_closed(n)
            assert P >= Ln, ("A2: P_n < L_n", arr)
            assert Ln >= U[n]
            if P == U[n]:
                a2_eq.append((s, b))
    print("n=%d: Case A1 %d arrangements OK (weights down, P'<=P, P'>=U_n; min(P-U_n)=%s, equalities=%d); "
          "Case A2 %d arrangements OK (weight bound, P>=L_n=%d>=U_n=%d); A2 equalities: %s"
          % (n, a1, a1_min_gap, a1_eq, a2, L_closed(n), U[n], a2_eq), flush=True)


def series_checks():
    N = 200
    U = U_list(N)
    # --- weight bound, all n<=80
    cnt = 0
    tight = []
    for n in range(2, 81):
        for s in range(2, n + 2):
            mb = min(v for v in range(2, n + 2) if v != s)   # 1 is at b_1, s is the subdiagonal
            assert (mb == 3) if s == 2 else (mb == 2)
            for c in range(2, n + 1):
                assert mb * s ** (c - 1) >= 3 * 2 ** (c - 1), ("WEIGHT BOUND FAILS", n, s, c)
                if mb * s ** (c - 1) == 3 * 2 ** (c - 1) and n == 80:
                    tight.append((s, c))
                cnt += 1
    print("(g) weight bound b_c s^(c-1) >= 3*2^(c-1): %d (n,s,c) cases with the smallest admissible b_c, "
          "n<=80: ALL OK; tight cases (n=80) s,c in %s ..." % (cnt, tight[:4]))
    # --- L_k : closed form vs composition recursion vs rational-function recurrence vs partial fractions
    lw = [None, 1] + [3 * 2 ** (c - 1) for c in range(2, N + 1)]
    Lrec = P_from_w(lw, N)
    Lrat = [1, 1]                       # (1-2x)/(1-3x-4x^2): L_k = 3L_(k-1)+4L_(k-2), L_0=1, L_1=3-2=1
    for k in range(2, N + 1):
        Lrat.append(3 * Lrat[-1] + 4 * Lrat[-2])
    for k in range(0, N + 1):
        assert Lrec[k] == L_closed(k) == Lrat[k], ("L CLOSED FORM FAILS", k)
        assert F(2, 5) * 4 ** k + F(3, 5) * (-1) ** k == Lrec[k]
    # denominator identity: (1 - x - sum_{c>=2} 3*2^(c-1) x^c) * (1-2x) == (1-4x)(1+x)  [checked to degree N]
    den = [1, -1] + [-3 * 2 ** (c - 1) for c in range(2, N + 1)]
    prod = [den[i] - 2 * (den[i - 1] if i else 0) for i in range(N + 1)]
    assert prod[:3] == [1, -3, -4] and all(v == 0 for v in prod[3:]), "denominator identity fails"
    print("(g) L_k = (2*4^k + 3(-1)^k)/5 for k=0..%d: equals composition recursion, the recurrence of "
          "(1-2x)/((1-4x)(1+x)), and the denominator identity holds to degree %d: ALL OK; L_0..L_6 = %s"
          % (N, N, Lrec[:7]))
    # --- truncation
    for n in range(1, 61):
        for Ntr in (n, n + 1, n + 7, 3 * n):
            wt = [None, 1] + [3 * 2 ** (c - 1) for c in range(2, Ntr + 1)]
            assert P_from_w(wt, n)[n] == L_closed(n)
            ut = [None] + [c + 1 for c in range(1, Ntr + 1)]
            assert P_from_w(ut, n)[n] == U[n]
        if n >= 2:
            ut = [None] + [c + 1 for c in range(1, n)]            # truncated one term too early
            assert P_from_w(ut, n)[n] == U[n] - (n + 1)
    print("(g) truncation at c=n (or later) leaves [x^n] unchanged for both series, n=1..60: OK "
          "(truncating at n-1 changes it by exactly n+1, as expected)")
    # --- A003480 g.f. vs recurrence
    uw = [None] + [c + 1 for c in range(1, N + 1)]
    Ugf = P_from_w(uw, N)
    assert Ugf == U, "A003480 gf != recurrence"
    # (1-x)^2/(1-4x+2x^2)
    V = []
    num = [1, -2, 1]
    for k in range(N + 1):
        v = (num[k] if k < 3 else 0) + (4 * V[k - 1] if k >= 1 else 0) - (2 * V[k - 2] if k >= 2 else 0)
        V.append(v)
    assert V == U
    print("(g) A003480: recurrence == 1/(1-sum (c+1)x^c) == (1-x)^2/(1-4x+2x^2) for n=0..%d: OK; U_0..U_13 = %s"
          % (N, U[:14]))
    assert U[:14] == [1, 2, 7, 24, 82, 280, 956, 3264, 11144, 38048, 129904, 443520, 1514272, 5170048]
    # --- final inequality
    assert L_closed(2) == 7 == U[2]
    for n in range(1, N + 1):
        assert U[n] > 0
    for n in range(3, N + 1):
        assert U[n] <= 4 * U[n - 1]
        assert U[n] <= 24 * 4 ** (n - 3)
        assert 5 * L_closed(n) >= 2 * 4 ** n - 3
        assert 2 * 4 ** n - 3 == 128 * 4 ** (n - 3) - 3
        assert L_closed(n) >= 25 * 4 ** (n - 3)
        assert L_closed(n) > U[n]
    print("(g) L_2 = U_2 = 7; for n=3..%d: U_n>0, U_n<=4U_(n-1), U_n<=24*4^(n-3), L_n>=25*4^(n-3), L_n>U_n: ALL OK"
          % N)
    print("    smallest margins: n=3: L=%d U=%d ; n=4: L=%d U=%d" % (L_closed(3), U[3], L_closed(4), U[4]))


if __name__ == "__main__":
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    series_checks()
    for n in range(2, NMAX + 1):
        t0 = time.time()
        stepA(n)
        print("    (%.1fs)" % (time.time() - t0), flush=True)
