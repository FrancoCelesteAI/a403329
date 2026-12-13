"""
Audit test 5: try to break the theorem and Lemma B.
(1) Full enumeration at n = 10 (11! = 39,916,800 arrangements) with the Fact-0 formula
    (formula validated against a generic permanent for n <= 9 in t1). int64, overflow bound asserted.
(2) n = 11..40: steepest-descent over swaps from many random starts (exact Python ints),
    looking for any arrangement with permanent < A003480(n); also the best s >= 2 arrangement found.
(3) Lemma B stress: random real-valued (rational) multisets, all >= 1, increasing order vs
    random rearrangements; and the same with some weights < 1 to see whether the hypothesis matters.
Usage: python t5_counterexample_hunt.py [skip10]
"""
import itertools
import random
import sys
import time
from fractions import Fraction as F
from math import factorial

import numpy as np

random.seed(403329)


def U_list(N):
    U = [1, 2, 7]
    for n in range(3, N + 1):
        U.append(4 * U[-1] - 2 * U[-2])
    return U


def Pn(s, b):
    n = len(b)
    P = [1]
    sp = [1]
    for _ in range(n):
        sp.append(sp[-1] * s)
    for k in range(1, n + 1):
        t = 0
        for c in range(1, k + 1):
            t += b[c - 1] * sp[c - 1] * P[k - c]
        P.append(t)
    return P[n]


def full_enum(n, chunk=400000):
    U = U_list(n)
    assert 2 ** (n - 1) * (n + 1) ** n < 2 ** 62
    total = factorial(n + 1)
    it = itertools.permutations(range(1, n + 2))
    done = 0
    gmin = None
    nmin = 0
    min2 = None
    t0 = time.time()
    while done < total:
        m = min(chunk, total - done)
        A = np.fromiter(itertools.chain.from_iterable(itertools.islice(it, m)),
                        dtype=np.int64, count=m * (n + 1)).reshape(m, n + 1)
        done += m
        s = A[:, 0]
        w = [None]
        sp = np.ones(m, dtype=np.int64)
        for c in range(1, n + 1):
            w.append(A[:, c] * sp)
            sp = sp * s
        P = [np.ones(m, dtype=np.int64)]
        for k in range(1, n + 1):
            acc = np.zeros(m, dtype=np.int64)
            for c in range(1, k + 1):
                acc += w[c] * P[k - c]
            P.append(acc)
        per = P[n]
        cm = int(per.min())
        if gmin is None or cm < gmin:
            gmin, nmin = cm, 0
        if cm == gmin:
            nmin += int((per == gmin).sum())
        sel = s >= 2
        if sel.any():
            v = int(per[sel].min())
            min2 = v if min2 is None else min(min2, v)
    print("(1) n=%d full enumeration: %d arrangements, min=%d, A003480(n)=%d, EQUAL=%s, #minimizers=%d, "
          "min over s>=2 = %d  (%.0fs)" % (n, total, gmin, U[n], gmin == U[n], nmin, min2, time.time() - t0),
          flush=True)


def descent(n, starts, force_s_ge2=False):
    best = None
    for _ in range(starts):
        arr = list(range(1, n + 2))
        random.shuffle(arr)
        if force_s_ge2 and arr[0] == 1:
            arr[0], arr[1] = arr[1], arr[0]
        cur = Pn(arr[0], arr[1:])
        improved = True
        while improved:
            improved = False
            bi = None
            for i in range(n + 1):
                for j in range(i + 1, n + 1):
                    arr[i], arr[j] = arr[j], arr[i]
                    if not (force_s_ge2 and arr[0] == 1):
                        v = Pn(arr[0], arr[1:])
                        if v < cur:
                            cur, bi = v, (i, j)
                    arr[i], arr[j] = arr[j], arr[i]
            if bi:
                arr[bi[0]], arr[bi[1]] = arr[bi[1]], arr[bi[0]]
                improved = True
        if best is None or cur < best[0]:
            best = (cur, list(arr))
    return best


def hunt():
    for n in (11, 12, 13, 14, 16, 20, 25, 30):
        U = U_list(n)
        starts = 30 if n <= 14 else (15 if n <= 16 else (6 if n <= 20 else 2))
        b1 = descent(n, starts)
        b2 = descent(n, max(2, starts // 3), force_s_ge2=True)
        assert b1[0] >= U[n], ("COUNTEREXAMPLE TO THEOREM", n, b1)
        assert b2[0] >= U[n], ("COUNTEREXAMPLE TO THEOREM", n, b2)
        print("(2) n=%d: swap-descent from %d random starts: best found = U_n? %s ; best with s>=2 is "
              "%.3g x U_n (s=%d, b_1=%d)" % (n, starts, b1[0] == U[n], b2[0] / U[n], b2[1][0], b2[1][1]),
              flush=True)


def Pw(b):
    P = [F(1)]
    for k in range(1, len(b) + 1):
        P.append(sum(b[c - 1] * P[k - c] for c in range(1, k + 1)))
    return P[-1]


def lemmaB_stress():
    bad = 0
    tot = 0
    for _ in range(4000):
        n = random.randint(2, 12)
        vals = sorted(F(random.randint(12, 200), 12) for _ in range(n))   # all >= 1, ties allowed
        base = Pw(vals)
        for _ in range(5):
            p = vals[:]
            random.shuffle(p)
            tot += 1
            if Pw(p) < base:
                bad += 1
    print("(3) Lemma B for arbitrary rational multisets with all weights >= 1 (ties allowed), n<=12: "
          "%d rearrangements, violations=%d" % (tot, bad))
    bad = 0
    tot = 0
    ex = None
    for _ in range(4000):
        n = random.randint(2, 8)
        vals = sorted(F(random.randint(0, 40), 12) for _ in range(n))     # weights in [0, 10/3], many < 1
        base = Pw(vals)
        for p in set(itertools.permutations(vals)) if n <= 5 else [random.sample(vals, n) for _ in range(20)]:
            tot += 1
            if Pw(list(p)) < base:
                bad += 1
                if ex is None or len(vals) < len(ex[0]):
                    ex = (vals, list(p), base, Pw(list(p)))
    print("    same with weights allowed below 1 (hypothesis b_1 >= 1 dropped): %d rearrangements, violations=%d"
          % (tot, bad))
    if ex:
        print("    example: increasing %s gives %s but %s gives %s" %
              ([str(v) for v in ex[0]], ex[2], [str(v) for v in ex[1]], ex[3]))


if __name__ == "__main__":
    lemmaB_stress()
    hunt()
    if len(sys.argv) < 2:
        full_enum(10)
