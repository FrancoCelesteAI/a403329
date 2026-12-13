"""
Audit test 3: Lemma B (s = 1).
For every permutation b of (2..n+1), n = 2..NMAX:
  * f(t) = P_n(b + t(b*-b)) is expanded as an exact integer polynomial in t;
  * f'(t) (differentiated polynomial) is compared COEFFICIENTWISE with
      sum_c D_c Q_(n-c)(b(t))                           (chain rule + derivative identity)
    and with  sum_{k<n} S_k (Q_(n-k) - Q_(n-k-1)) + S_n Q_0   (Abel summation);
  * S_n == 0 and S_k <= 0 are checked;
  * f'(j/8) <= 0 for j = 0..8, and each Q_(m)(b(t)) - Q_(m-1)(b(t)) >= 0 at those t;
  * f(0) >= f(1) = A003480(n).
Then Lemma B itself (P_n(b) >= P_n(b*)) for every permutation up to n = NB.
Usage: python t3_lemmaB.py NMAX NB
"""
import itertools
import sys
import time


def U_list(N):
    U = [1, 2, 7]
    for n in range(3, N + 1):
        U.append(4 * U[-1] - 2 * U[-2])
    return U


def padd(p, q):
    if len(p) < len(q):
        p, q = q, p
    r = list(p)
    for i, v in enumerate(q):
        r[i] += v
    return r


def pmul(p, q):
    r = [0] * (len(p) + len(q) - 1)
    for i, u in enumerate(p):
        if u:
            for j, v in enumerate(q):
                r[i + j] += u * v
    return r


def pscale(p, k):
    return [k * v for v in p]


def strip(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def peval_scaled(p, j, den):
    """returns den^deg * p(j/den) as an exact integer (sign-preserving since den > 0)."""
    d = len(p) - 1
    return sum(c * j ** i * den ** (d - i) for i, c in enumerate(p))


def run(n):
    U = U_list(n)
    bstar = list(range(2, n + 2))
    cnt = 0
    max_fprime = None
    zero_fprime = 0
    for b in itertools.permutations(bstar):
        D = [bstar[i] - b[i] for i in range(n)]
        S = list(itertools.accumulate(D))
        assert S[-1] == 0
        assert all(x <= 0 for x in S), ("S_k > 0", b)
        lin = [[b[i], D[i]] for i in range(n)]            # b_c(t) = b_c + t D_c
        P = [[1]]
        for k in range(1, n + 1):
            acc = [0]
            for c in range(1, k + 1):
                acc = padd(acc, pmul(lin[c - 1], P[k - c]))
            P.append(acc)
        f = P[n]
        fp = strip([i * f[i] for i in range(1, len(f))] or [0])
        Q = []
        for m in range(n):
            acc = [0]
            for k in range(m + 1):
                acc = padd(acc, pmul(P[k], P[m - k]))
            Q.append(acc)
        g = [0]
        for c in range(1, n + 1):
            g = padd(g, pscale(Q[n - c], D[c - 1]))
        assert strip(g) == fp, ("CHAIN RULE / DERIVATIVE IDENTITY FAILS", b)
        h = pscale(Q[0], S[n - 1])
        for k in range(1, n):
            diff = padd(Q[n - k], pscale(Q[n - k - 1], -1))
            h = padd(h, pscale(diff, S[k - 1]))
        assert strip(h) == fp, ("ABEL SUMMATION FAILS", b)
        for j in range(0, 9):
            v = peval_scaled(fp, j, 8)
            assert v <= 0, ("f'(t) > 0", b, j)
            if v == 0:
                zero_fprime += 1
            if max_fprime is None or v * 1.0 / 8 ** (len(fp) - 1) > max_fprime:
                max_fprime = v * 1.0 / 8 ** (len(fp) - 1)
            for m in range(1, n):
                # compare Q_m and Q_(m-1) at t=j/8 on a common scale 8^m (deg Q_m <= m)
                qm = sum(c * j ** i * 8 ** (m - i) for i, c in enumerate(Q[m]))
                qm1 = sum(c * j ** i * 8 ** (m - i) for i, c in enumerate(Q[m - 1]))
                assert qm >= qm1, ("Q difference negative", b, j, m)
        f0 = f[0]
        f1 = sum(f)
        assert f1 == U[n], ("P_n(b*) != U_n", n, f1, U[n])
        assert f0 >= f1, ("LEMMA B FAILS", b)
        cnt += 1
    print("n=%d: %d permutations b; f' == sum D_c Q_(n-c) (as polynomials) OK; Abel form OK; "
          "S_k<=0, S_n=0 OK; f'(j/8)<=0 for j=0..8 OK (zero only %d times = the b=b* rows: %s); "
          "Q increments >=0 OK; f(0)>=f(1)=U_n OK"
          % (n, cnt, zero_fprime, zero_fprime == 9), flush=True)


def lemmaB_only(n):
    U = U_list(n)
    bstar = tuple(range(2, n + 2))
    cnt = 0
    eq = 0
    for b in itertools.permutations(bstar):
        P = [1]
        for k in range(1, n + 1):
            t = 0
            for c in range(1, k + 1):
                t += b[c - 1] * P[k - c]
            P.append(t)
        assert P[n] >= U[n], ("LEMMA B FAILS", b)
        if P[n] == U[n]:
            eq += 1
            assert b == bstar, ("unexpected second minimiser at s=1", b)
        cnt += 1
    print("Lemma B direct, n=%d: %d permutations, P_n(b) >= U_n all OK, equality only at b* (%d case)"
          % (n, cnt, eq), flush=True)


if __name__ == "__main__":
    NMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 8
    NB = int(sys.argv[2]) if len(sys.argv) > 2 else 9
    for n in range(2, NMAX + 1):
        t0 = time.time()
        run(n)
        print("    (%.1fs)" % (time.time() - t0), flush=True)
    for n in range(2, NB + 1):
        lemmaB_only(n)
