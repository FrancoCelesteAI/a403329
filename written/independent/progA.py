# Program A: explicit n x n matrix per arrangement, generic Ryser permanent, int64.
# Exactness: Ryser term = prod of n row sums, each <= n(n+1) ... actually <= sum of all
# entries <= (n+1)(n+2)/2 = 55 for n=9; 55^9 = 4.6e15 < 9.2e18, and the sum over 512
# subsets < 2.4e18 < 9.2e18, so int64 never overflows for n <= 9.
import sys, itertools, time, numpy as np
from multiprocessing import Pool


def build(pi, n):  # pi 0-indexed list of length n+1; pi[k-1] == pi_k
    M = [[0] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            d = j - i
            if d == 0:
                M[i][j] = pi[n - 1]
            elif d == -1:
                M[i][j] = pi[n]
            elif d > 0:
                M[i][j] = pi[n - d - 1]
    return M


def ryser_batch(Ms, n):  # Ms: (B,n,n) int64 -> (B,) permanents
    masks = np.array([[(s >> j) & 1 for j in range(n)] for s in range(1 << n)], dtype=np.int64)
    sign = np.array([(-1) ** (n - bin(s).count("1")) for s in range(1 << n)], dtype=np.int64)
    rs = np.matmul(Ms, masks.T)  # (B,n,2^n) row sums over column subsets
    return (np.prod(rs, axis=1) * sign).sum(axis=1)


def ryser_py(M):  # scalar generic Ryser, Python big ints
    n = len(M)
    tot = 0
    for s in range(1, 1 << n):
        p = 1
        for i in range(n):
            p *= sum(M[i][j] for j in range(n) if s >> j & 1)
        tot += (-1) ** (n - bin(s).count("1")) * p
    return tot


def task(args):
    n, pre = args
    rest = [v for v in range(1, n + 2) if v not in pre]
    best = None
    cnt = 0
    first = None
    it = itertools.permutations(rest)
    while True:
        chunk = list(itertools.islice(it, 3000))
        if not chunk:
            break
        P = np.array([list(pre) + list(c) for c in chunk], dtype=np.int64)  # (B,n+1)
        B = len(P)
        Ms = np.zeros((B, n, n), dtype=np.int64)
        for i in range(n):
            for j in range(n):
                d = j - i
                if d == 0:
                    Ms[:, i, j] = P[:, n - 1]
                elif d == -1:
                    Ms[:, i, j] = P[:, n]
                elif d > 0:
                    Ms[:, i, j] = P[:, n - d - 1]
        perms = ryser_batch(Ms, n)
        m = int(perms.min())
        if best is None or m < best:
            best = m
            cnt = int((perms == m).sum())
            first = P[int(np.argmax(perms == m))].tolist()
        elif m == best:
            cnt += int((perms == m).sum())
    return best, cnt, first


if __name__ == "__main__":
    assert ryser_py([[2, 3], [1, 2]]) == 7
    assert ryser_py([[2, 3, 4], [1, 2, 3], [0, 1, 2]]) == 24
    assert ryser_py([[2, 3, 4, 5], [1, 2, 3, 4], [0, 1, 2, 3], [0, 0, 1, 2]]) == 82
    assert build([3, 2, 1], 2) == [[2, 3], [1, 2]]
    assert build([4, 3, 2, 1], 3) == [[2, 3, 4], [1, 2, 3], [0, 1, 2]]
    assert build([5, 4, 3, 2, 1], 4) == [[2, 3, 4, 5], [1, 2, 3, 4], [0, 1, 2, 3], [0, 0, 1, 2]]
    print("builder+Ryser match published examples", flush=True)
    nmax = int(sys.argv[1])
    for n in range(2, nmax + 1):
        t = time.time()
        tasks = [(n, (a, b)) for a in range(1, n + 2) for b in range(1, n + 2) if a != b]
        with Pool(16) as p:
            res = p.map(task, tasks, chunksize=1)
        best = min(r[0] for r in res)
        cnt = sum(r[1] for r in res if r[0] == best)
        first = next(r[2] for r in res if r[0] == best)
        assert ryser_py(build(first, n)) == best
        print(f"A n={n} min={best} count={cnt} sub={first[n]} row={first[n-1::-1]} secs={time.time()-t:.1f}", flush=True)
