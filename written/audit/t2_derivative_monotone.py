"""
Audit test 2.
(c) dP_n/db_c == Q_(n-c) at random rational points (exact, Fractions). The derivative is
    computed independently: P_n is expanded as an exact polynomial in the single variable
    x = b_c (other coordinates fixed rationals), differentiated, and evaluated.
(d) Claim: all b_c >= 0 and b_1 >= 1  =>  P_k >= P_(k-1) >= 0 and Q_t >= Q_(t-1).
    Random exact tests under the hypotheses; explicit counterexamples when weakened.
"""
import random
from fractions import Fraction as F

random.seed(20261211)


def P_list(b):
    n = len(b)
    P = [F(1)]
    for k in range(1, n + 1):
        P.append(sum(b[c - 1] * P[k - c] for c in range(1, k + 1)))
    return P


def Q_list(P):
    return [sum(P[k] * P[t - k] for k in range(t + 1)) for t in range(len(P))]


def padd(p, q):
    r = [F(0)] * max(len(p), len(q))
    for i, v in enumerate(p):
        r[i] += v
    for i, v in enumerate(q):
        r[i] += v
    return r


def pmul(p, q):
    r = [F(0)] * (len(p) + len(q) - 1)
    for i, u in enumerate(p):
        for j, v in enumerate(q):
            r[i + j] += u * v
    return r


def dPn_dbc_exact(b, c):
    """exact d/db_c of P_n at point b, via polynomial in x=b_c."""
    n = len(b)
    bp = [[F(v)] for v in b]
    bp[c - 1] = [F(0), F(1)]
    P = [[F(1)]]
    for k in range(1, n + 1):
        acc = [F(0)]
        for cc in range(1, k + 1):
            acc = padd(acc, pmul(bp[cc - 1], P[k - cc]))
        P.append(acc)
    poly = P[n]
    x = b[c - 1]
    return sum(i * poly[i] * x ** (i - 1) for i in range(1, len(poly)))


def rnd(lo, hi):
    return F(random.randint(lo * 12, hi * 12), random.choice([1, 2, 3, 4, 6, 12]))


# ---------- (c)
tests = 0
for n in range(1, 13):
    for _ in range(40):
        b = [rnd(-5, 9) for _ in range(n)]
        P = P_list(b)
        Q = Q_list(P)
        for c in range(1, n + 1):
            d = dPn_dbc_exact(b, c)
            assert d == Q[n - c], ("DERIVATIVE IDENTITY FAILS", n, c, b)
            tests += 1
print("(c) dP_n/db_c == Q_(n-c): %d exact checks, n=1..12, random rationals in [-5,9] (signs mixed): ALL OK" % tests)

# ---------- (d) under hypotheses
cnt = 0
for trial in range(30000):
    n = random.randint(1, 14)
    b = [F(random.randint(0, 60), random.choice([1, 2, 3, 5, 7])) for _ in range(n)]
    mode = trial % 4
    if mode == 0:
        b[0] = F(1)                      # boundary b_1 = 1
    elif mode == 1:
        b[0] = F(1) + F(random.randint(0, 40), 7)
    elif mode == 2:
        b = [F(1)] + [F(0)] * (n - 1)    # extreme: all other weights zero
    else:
        b[0] = F(1) + F(random.randint(0, 3), 1000)
        for i in range(1, n):
            if random.random() < 0.5:
                b[i] = F(0)
    P = P_list(b)
    Q = Q_list(P)
    for k in range(1, n + 1):
        assert P[k] >= P[k - 1] >= 0, ("P MONOTONE FAILS", b, k)
        assert Q[k] >= Q[k - 1], ("Q MONOTONE FAILS", b, k)
    cnt += 1
print("(d) P_k, Q_t monotone under (b_c>=0, b_1>=1): %d random exact trials, n<=14, incl. b_1=1 and zeros: ALL OK" % cnt)

# ---------- (d) weakened hypotheses: search for counterexamples
def find_cex(gen, what, tries=20000):
    for _ in range(tries):
        b = gen()
        P = P_list(b)
        Q = Q_list(P)
        n = len(b)
        for k in range(1, n + 1):
            if what == "P" and not (P[k] >= P[k - 1] >= 0):
                return b, k, [str(v) for v in P]
            if what == "Q" and not (Q[k] >= Q[k - 1]):
                return b, k, [str(v) for v in Q]
    return None


def gen_b1_small():
    n = random.randint(1, 6)
    return [F(random.randint(0, 11), 12)] + [F(random.randint(0, 30), 3) for _ in range(n - 1)]


def gen_neg():
    n = random.randint(2, 6)
    b = [F(1) + F(random.randint(0, 30), 3)] + [F(random.randint(0, 30), 3) for _ in range(n - 1)]
    b[random.randint(1, n - 1)] = -F(random.randint(1, 60), 3)
    return b


for name, gen in (("b_1 < 1 (others >= 0)", gen_b1_small), ("b_1 >= 1 but one b_c < 0", gen_neg)):
    for what in ("P", "Q"):
        r = find_cex(gen, what)
        if r is None:
            print("    weakened [%s]: no %s-counterexample found in 20000 tries" % (name, what))
        else:
            b, k, seq = r
            print("    weakened [%s]: %s-monotonicity FAILS at index %d for b=%s ; sequence=%s"
                  % (name, what, k, [str(v) for v in b], seq))

# hand-picked minimal counterexamples
for b in ([F(1, 4)], [F(1), F(-5)], [F(1, 2), F(0)]):
    P = P_list(b)
    Q = Q_list(P)
    print("    b=%s -> P=%s Q=%s" % ([str(v) for v in b], [str(v) for v in P], [str(v) for v in Q]))
