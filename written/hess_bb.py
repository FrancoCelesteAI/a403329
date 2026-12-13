"""
Program 1 (search with safe pruning) for OEIS A403329:
a(n) = minimum permanent of an n X n Hessenberg-Toeplitz matrix whose n+1 diagonals
(one subdiagonal s, the main diagonal a_0, superdiagonals a_1..a_(n-1)) carry the
integers 1..n+1, each used once.

Permanent of such a matrix: P_0 = 1, P_k = sum_{j=0}^{k-1} a_j * s^j * P_(k-1-j).

Pruning is exact, not a guess: every entry is positive, so the permanent can only grow
when an entry grows. Replacing every still-unplaced entry by the smallest unused number
therefore gives a true lower limit for the whole branch. A branch is dropped only when
that lower limit is already >= the best real matrix found so far.

Usage: python hess_bb.py N_FROM N_TO [workers]
"""
import sys
import time
from multiprocessing import Pool


def perm_from(s, a):
    n = len(a)
    P = [1] + [0] * n
    sp = [1] * (n + 1)
    for i in range(1, n + 1):
        sp[i] = sp[i - 1] * s
    for k in range(1, n + 1):
        t = 0
        for j in range(k):
            t += a[j] * sp[j] * P[k - 1 - j]
        P[k] = t
    return P[n]


def search_top(args):
    """Search every matrix with the given subdiagonal s and main diagonal a0."""
    n, s, a0, upper = args
    sp = [1] * (n + 1)
    for i in range(1, n + 1):
        sp[i] = sp[i - 1] * s
    used = [False] * (n + 2)
    used[s] = True
    used[a0] = True
    a = [0] * n
    a[0] = a0
    P = [0] * (n + 1)
    P[0] = 1
    P[1] = a0
    best = upper
    best_arr = None
    nodes = 0
    Q = [0] * (n + 1)

    def lower_limit(k):
        # entries a[0..k-1] are placed; fill the rest with the smallest unused number
        m = 1
        while used[m]:
            m += 1
        for i in range(k + 1):
            Q[i] = P[i]
        for i in range(k + 1, n + 1):
            t = 0
            for j in range(i):
                aj = a[j] if j < k else m
                t += aj * sp[j] * Q[i - 1 - j]
            Q[i] = t
        return Q[n]

    def dfs(k):
        nonlocal best, best_arr, nodes
        nodes += 1
        if k == n:
            if P[n] < best:
                best = P[n]
                best_arr = (s, tuple(a))
            return
        if lower_limit(k) >= best:
            return
        for v in range(1, n + 2):
            if used[v]:
                continue
            used[v] = True
            a[k] = v
            t = 0
            for j in range(k + 1):
                t += a[j] * sp[j] * P[k - j]
            P[k + 1] = t
            dfs(k + 1)
            used[v] = False
        a[k] = 0

    dfs(1)
    return best, best_arr, nodes


def solve(n, workers):
    if n == 0:
        return 1, None, 0
    if n == 1:
        # 1 X 1 matrix: the single entry is the main diagonal; smallest choice is 1
        return 1, (2, (1,)), 0
    # a real matrix to start from: subdiagonal 1, first row 2, 3, ..., n+1
    upper = perm_from(1, list(range(2, n + 2)))
    tasks = [(n, s, a0, upper) for s in range(1, n + 2) for a0 in range(1, n + 2) if a0 != s]
    best, arr, nodes = upper, (1, tuple(range(2, n + 2))), 0
    with Pool(workers) as pool:
        for b, ar, nd in pool.imap_unordered(search_top, tasks):
            nodes += nd
            if b < best:
                best, arr = b, ar
    return best, arr, nodes


if __name__ == "__main__":
    lo, hi = int(sys.argv[1]), int(sys.argv[2])
    workers = int(sys.argv[3]) if len(sys.argv) > 3 else 12
    for n in range(lo, hi + 1):
        t0 = time.time()
        best, arr, nodes = solve(n, workers)
        print("n=%d  a(n)=%d  matrix(s, first row)=%s  branches=%d  seconds=%.1f"
              % (n, best, arr, nodes, time.time() - t0), flush=True)
