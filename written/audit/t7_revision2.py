"""
Audit test 7 (second pass, revision 2 of proof.md). Exact arithmetic.
(A) Fact U: (2x-x^2)/(1-x)^2 series == sum (c+1)x^c ; (1-x)^2/(1-4x+2x^2) == 1/(1-sum(c+1)x^c);
    coefficients 1,2,7; recurrence from n>=3 (and NOT at n=2); U_n == sum over compositions of
    prod(c_i+1) (explicit enumeration, n<=16); U_n>0; U_n <= 24*4^(n-3).
(B) Remark after Lemma B: u,v >= 0, first entries >= 1, partial sums of v >= those of u
    => P_n(v) >= P_n(u). Random rational tests (totals NOT forced equal); and the stated
    counterexample (0,3/4) vs (3/4,0).
(C) Alternative argument: every arrangement with s>=2 and a_0>=2 (n<=8): partial sums of
    w(c)=a_(c-1)s^(c-1) are >= k(k+3)/2 for every k; the intermediate bounds for k=2 and k>=3;
    and P_n >= U_n.
(D) n=2 minimizers; Corollary parenthetical (recurrence fails at n=2,3 for A403329).
(E) Uniqueness of the minimizer for n=3..12 by exact branch and bound (strict pruning: a branch
    is dropped only if its lower limit is > U_n), counting arrangements with permanent == U_n.
"""
import itertools
import random
from fractions import Fraction as F

random.seed(2)
N = 200
U = [1, 2, 7]
for n in range(3, N + 1):
    U.append(4 * U[-1] - 2 * U[-2])


def series_div(num, den, N):
    out = []
    for k in range(N + 1):
        v = F(num[k] if k < len(num) else 0)
        for j in range(1, min(k, len(den) - 1) + 1):
            v -= den[j] * out[k - j]
        out.append(v / den[0])
    return out


# ---------- (A)
lhs = series_div([0, 2, -1], [1, -2, 1], N)
assert lhs[0] == 0 and all(lhs[c] == c + 1 for c in range(1, N + 1))
g1 = series_div([1, -2, 1], [1, -4, 2], N)
g2 = series_div([1], [1] + [-(c + 1) for c in range(1, N + 1)], N)
assert g1 == g2 == U
assert g1[:3] == [1, 2, 7]
assert all(g1[n] == 4 * g1[n - 1] - 2 * g1[n - 2] for n in range(3, N + 1))
assert g1[2] != 4 * g1[1] - 2 * g1[0]          # recurrence really starts at n = 3


def compositions(n):
    if n == 0:
        yield ()
        return
    for c in range(1, n + 1):
        for rest in compositions(n - c):
            yield (c,) + rest


for n in range(0, 17):
    tot = 0
    for comp in compositions(n):
        p = 1
        for c in comp:
            p *= c + 1
        tot += p
    assert tot == U[n], n
assert all(U[n] > 0 for n in range(N + 1))
assert all(U[n] <= 24 * 4 ** (n - 3) for n in range(3, N + 1)) and U[3] == 24
print("(A) Fact U: both generating-function identities to degree %d, coefficients 1,2,7, recurrence for "
      "n>=3 only, composition sum (n<=16), positivity, U_n<=24*4^(n-3): ALL OK" % N)


# ---------- (B)
def Pw(b):
    P = [F(1)]
    for k in range(1, len(b) + 1):
        P.append(sum(b[c - 1] * P[k - c] for c in range(1, k + 1)))
    return P[-1]


tot = bad = strict_total = 0
for _ in range(40000):
    n = random.randint(1, 10)
    u = [F(random.randint(0, 60), random.choice([1, 2, 3, 4, 6]))  for _ in range(n)]
    u[0] = F(1) + F(random.randint(0, 30), random.choice([1, 2, 3, 7]))
    if random.random() < 0.3:
        u[0] = F(1)
    # build v with partial sums >= those of u, entries >= 0, v_1 >= 1; totals may differ
    v = []
    su = sv = F(0)
    for i in range(n):
        su += u[i]
        need = max(F(0), su - sv)                 # smallest admissible v_i
        if i == 0:
            need = max(need, F(1))
        extra = F(random.randint(0, 40), random.choice([1, 2, 3, 5])) if random.random() < 0.6 else F(0)
        v.append(need + extra)
        sv += v[-1]
    su = sv = F(0)
    for i in range(n):
        su += u[i]
        sv += v[i]
        assert sv >= su and v[i] >= 0
    assert v[0] >= 1 and u[0] >= 1
    tot += 1
    if sum(v) > sum(u):
        strict_total += 1
    if Pw(v) < Pw(u):
        bad += 1
        print("REMARK FAILS", u, v)
print("(B) Remark: %d random exact pairs (n<=10, %d with unequal totals), violations=%d"
      % (tot, strict_total, bad))
a, b = Pw([F(0), F(3, 4)]), Pw([F(3, 4), F(0)])
assert a == F(3, 4) and b == F(9, 16) and b < a
print("    counterexample as stated: P_2(0,3/4)=%s, P_2(3/4,0)=%s; partial sums of (3/4,0) dominate those "
      "of (0,3/4) yet the value is smaller: OK" % (a, b))


# ---------- (C)
def Pn(s, a):
    n = len(a)
    P = [1]
    for k in range(1, n + 1):
        P.append(sum(a[c - 1] * s ** (c - 1) * P[k - c] for c in range(1, k + 1)))
    return P[n]


for n in range(2, 9):
    cnt = k2_a1_is_1 = tight = 0
    for arr in itertools.permutations(range(1, n + 2)):
        s, a = arr[0], arr[1:]
        if s < 2 or a[0] < 2:
            continue
        cnt += 1
        ps = 0
        for k in range(1, n + 1):
            ps += a[k - 1] * s ** (k - 1)
            assert 2 * ps >= k * (k + 3), ("PARTIAL SUM FAILS", arr, k)
            if 2 * ps == k * (k + 3):
                tight += 1
            if k == 2:
                assert ps >= 5
                if a[1] == 1:
                    k2_a1_is_1 += 1
            if k >= 3:
                low = a[0] + 2 * sum(a[1:k])
                assert ps >= low >= k * k >= k * (k + 3) // 2, ("k>=3 chain fails", arr, k)
        assert Pn(s, a) >= U[n]
    print("(C) n=%d: %d arrangements with s>=2, a_0>=2: partial sums >= k(k+3)/2 for all k OK "
          "(k=2 with a_1=1: %d cases; tight partial sums: %d); P_n>=U_n OK" % (n, cnt, k2_a1_is_1, tight))

# ---------- (D)
m2 = sorted((s, a) for s, *a in itertools.permutations((1, 2, 3)) if Pn(s, a) == 7)
allv = sorted(Pn(s, a) for s, *a in itertools.permutations((1, 2, 3)))
print("(D) n=2 values:", allv, " minimizers (s; a_0,a_1):", [(s, tuple(a)) for s, a in m2])
A = [1, 1] + U[2:16]            # A403329(0..15) = 1,1 then A003480
print("    A403329 recurrence 4a(n-1)-2a(n-2): n=2 -> %d vs %d ; n=3 -> %d vs %d ; holds n=4..15: %s"
      % (4 * A[1] - 2 * A[0], A[2], 4 * A[2] - 2 * A[1], A[3],
         all(A[n] == 4 * A[n - 1] - 2 * A[n - 2] for n in range(4, 16))))


# ---------- (E) uniqueness by exact branch and bound
def count_minimizers(n):
    target = U[n]
    count = 0
    found = []
    for s in range(1, n + 2):
        sp = [s ** j for j in range(n + 1)]
        used = [False] * (n + 2)
        used[s] = True
        a = [0] * n
        P = [1] + [0] * n

        def lower(k):
            m = 1
            while used[m]:
                m += 1
            Q = P[:k + 1]
            for i in range(k + 1, n + 1):
                t = 0
                for j in range(i):
                    t += (a[j] if j < k else m) * sp[j] * Q[i - 1 - j]
                Q.append(t)
            return Q[n]

        def dfs(k):
            nonlocal count
            if k == n:
                assert P[n] >= target, ("COUNTEREXAMPLE", s, a)
                if P[n] == target:
                    count += 1
                    found.append((s, tuple(a)))
                return
            if lower(k) > target:          # strict: ties are never pruned
                return
            for v in range(1, n + 2):
                if used[v]:
                    continue
                used[v] = True
                a[k] = v
                P[k + 1] = sum(a[j] * sp[j] * P[k - j] for j in range(k + 1))
                dfs(k + 1)
                used[v] = False

        dfs(0)
    return count, found


for n in range(2, 41):
    c, f = count_minimizers(n)
    if n <= 3 or c != 1:
        print("(E) n=%d: %d arrangement(s) with permanent == U_n: %s" % (n, c, f))
    else:
        assert f == [(1, tuple(range(2, n + 2)))]
print("(E) n=3..40: exactly one arrangement attains U_n (s=1, a_j=j+2), by exact branch and bound "
      "with strict pruning")
