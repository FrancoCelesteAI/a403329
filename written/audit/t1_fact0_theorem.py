"""
Audit test 1 (independent of hess_bb.py).
(a) Fact 0: per(M) == P_n for EVERY arrangement, where M is built exactly as the
    Mathematica reference ToeplitzMatrix[col,row] does, and per is a generic permanent
    (literal sum over permutations for n<=6; generic column-subset DP for n<=NMAX).
    Also checks that the Statement's model H(n) is entrywise the Mathematica matrix.
(b) Theorem: min over all (n+1)! arrangements == A003480(n), n = 2..NMAX.
Exact integer arithmetic throughout (Python ints, or int64 with a proven no-overflow bound).
Usage: python t1_fact0_theorem.py NMAX
"""
import itertools
import sys
import time
import numpy as np
from math import factorial


def U_list(N):
    U = [1, 2, 7]
    for n in range(3, N + 1):
        U.append(4 * U[-1] - 2 * U[-2])
    return U


def toeplitz_mathematica(pi, n):
    """pi is a tuple of length n+1; pi[0] is Mathematica pi[[1]].
    col = {pi[[n]], pi[[n+1]], 0, ..., 0}; row = {pi[[n]], pi[[n-1]], ..., pi[[1]]}.
    ToeplitzMatrix[col,row][i][j] = col[i-j] if i>=j else row[j-i]."""
    col = [pi[n - 1], pi[n]] + [0] * (n - 2)
    row = [pi[n - 1 - j] for j in range(n)]
    return [[(col[i - j] if i >= j else row[j - i]) for j in range(n)] for i in range(n)]


def statement_model(pi, n):
    """Statement: M[i+1][i] = s, M[i][i+j] = a_j, else 0, with s = pi[[n+1]], a_j = pi[[n-j]]."""
    s = pi[n]
    a = [pi[n - 1 - j] for j in range(n)]
    M = [[0] * n for _ in range(n)]
    for i in range(n - 1):
        M[i + 1][i] = s
    for i in range(n):
        for j in range(n - i):
            M[i][i + j] = a[j]
    return M, s, a


def per_literal(M):
    n = len(M)
    tot = 0
    for sg in itertools.permutations(range(n)):
        p = 1
        for i in range(n):
            p *= M[i][sg[i]]
            if p == 0:
                break
        tot += p
    return tot


def per_subset_dp(M):
    n = len(M)
    dp = [0] * (1 << n)
    dp[0] = 1
    for mask in range(1, 1 << n):
        r = bin(mask).count("1") - 1
        t = 0
        for j in range(n):
            if mask >> j & 1:
                t += dp[mask ^ (1 << j)] * M[r][j]
        dp[mask] = t
    return dp[-1]


def P_formula(s, a):
    n = len(a)
    w = [None] + [a[c - 1] * s ** (c - 1) for c in range(1, n + 1)]
    P = [1]
    for k in range(1, n + 1):
        P.append(sum(w[c] * P[k - c] for c in range(1, k + 1)))
    return P[n]


def small_exact(nmax_literal=6, nmax_dp=7):
    for n in range(2, nmax_dp + 1):
        t0 = time.time()
        cnt = 0
        mn = None
        for pi in itertools.permutations(range(1, n + 2)):
            M = toeplitz_mathematica(pi, n)
            M2, s, a = statement_model(pi, n)
            assert M == M2, ("model mismatch", n, pi)
            p_dp = per_subset_dp(M)
            if n <= nmax_literal:
                assert per_literal(M) == p_dp, ("literal vs dp", n, pi)
            pf = P_formula(s, a)
            assert pf == p_dp, ("FACT 0 FAILS", n, pi, pf, p_dp)
            cnt += 1
            mn = p_dp if mn is None else min(mn, p_dp)
        print("pure-python n=%d: %d arrangements, model==Mathematica, Fact0 OK%s, min=%d  (%.1fs)"
              % (n, cnt, " (literal perm sum too)" if n <= nmax_literal else " (subset DP)", mn,
                 time.time() - t0), flush=True)


def numpy_run(n, chunk=20000):
    """Generic permanent (column-subset DP, no use of the zero pattern) for all (n+1)! arrangements."""
    U = U_list(n)
    bound = 2 ** (n - 1) * (n + 1) ** n  # per <= #compositions * max product of weights
    assert bound < 2 ** 62, "int64 could overflow"
    total = factorial(n + 1)
    it = itertools.permutations(range(1, n + 2))
    done = 0
    gmin = None
    minimizers = []
    min_s_ge2 = None
    min_A2 = None
    nmask = 1 << n
    pop = [bin(m).count("1") for m in range(nmask)]
    while done < total:
        m = min(chunk, total - done)
        A = np.fromiter(itertools.chain.from_iterable(itertools.islice(it, m)),
                        dtype=np.int64, count=m * (n + 1)).reshape(m, n + 1)
        done += m
        # Mathematica matrix, vectorised: entry (i,j)
        M = np.zeros((m, n, n), dtype=np.int64)
        for i in range(n):
            for j in range(n):
                if j >= i:
                    M[:, i, j] = A[:, n - 1 - (j - i)]   # row[j-i] = pi[[n-(j-i)]]
                elif i - j == 1:
                    M[:, i, j] = A[:, n]                 # col[1] = pi[[n+1]]
        dp = np.zeros((nmask, m), dtype=np.int64)
        dp[0] = 1
        for mask in range(1, nmask):
            r = pop[mask] - 1
            acc = np.zeros(m, dtype=np.int64)
            for j in range(n):
                if mask >> j & 1:
                    acc += dp[mask ^ (1 << j)] * M[:, r, j]
            dp[mask] = acc
        per = dp[nmask - 1]
        # Fact 0 formula
        s = A[:, n]
        P = [np.ones(m, dtype=np.int64)]
        w = [None]
        sp = np.ones(m, dtype=np.int64)
        for c in range(1, n + 1):
            w.append(A[:, n - c] * sp)   # b_c = a_(c-1) = pi[[n-c+1]]
            sp = sp * s
        for k in range(1, n + 1):
            acc = np.zeros(m, dtype=np.int64)
            for c in range(1, k + 1):
                acc += w[c] * P[k - c]
            P.append(acc)
        bad = np.nonzero(P[n] != per)[0]
        assert bad.size == 0, ("FACT 0 FAILS", n, A[bad[0]].tolist())
        assert int(per.max()) <= bound
        cm = int(per.min())
        if gmin is None or cm < gmin:
            gmin = cm
            minimizers = []
        if cm == gmin:
            for idx in np.nonzero(per == gmin)[0]:
                minimizers.append(A[idx].tolist())
        sel = s >= 2
        if sel.any():
            v = int(per[sel].min())
            min_s_ge2 = v if min_s_ge2 is None else min(min_s_ge2, v)
        sel2 = sel & (A[:, n - 1] == 1)   # b_1 = a_0 = pi[[n]] = 1
        if sel2.any():
            v = int(per[sel2].min())
            min_A2 = v if min_A2 is None else min(min_A2, v)
    # minimizers as (s; b_1..b_n)
    mins = sorted((p[n], tuple(p[n - c] for c in range(1, n + 1))) for p in minimizers)
    ok = (gmin == U[n])
    star = (1, tuple(range(2, n + 2)))
    print("n=%d: %d arrangements, Fact0 OK on all (generic DP), min per=%d, A003480(n)=%d, EQUAL=%s, "
          "#minimizers=%d, b* is minimizer=%s, min over s>=2: %s, min over CaseA2: %s"
          % (n, total, gmin, U[n], ok, len(mins), star in mins, min_s_ge2, min_A2), flush=True)
    if len(mins) <= 6:
        print("    minimizers (s; b_1..b_n):", mins, flush=True)
    return ok


if __name__ == "__main__":
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 9
    small_exact()
    allok = True
    for n in range(2, NMAX + 1):
        t0 = time.time()
        allok &= numpy_run(n)
        print("    (%.1fs)" % (time.time() - t0), flush=True)
    print("THEOREM HOLDS FOR n=2..%d: %s" % (NMAX, allok))
