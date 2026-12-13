"""
Audit test 6: Fact 0 as a structural (polynomial) identity, not just at integer points.
For n = 1..9: enumerate every permutation sigma of {1..n} with sigma(i) >= i-1 for all i,
record its monomial in the formal symbols s, a_0..a_(n-1), and check that
  * there are exactly 2^(n-1) of them,
  * each one is a union of consecutive blocks (row i -> column i+c-1, rows i+1..i+c-1 -> subdiagonal),
  * the map to compositions of n is a bijection and the monomial is prod a_(c-1) s^(c-1).
"""
import itertools


def compositions(n):
    if n == 0:
        yield ()
        return
    for c in range(1, n + 1):
        for rest in compositions(n - c):
            yield (c,) + rest


for n in range(1, 10):
    seen = {}
    for sg in itertools.permutations(range(1, n + 1)):
        if any(sg[i - 1] < i - 1 for i in range(1, n + 1)):
            continue
        # monomial from the matrix entries: M[i][j] = s if j == i-1, a_(j-i) if j >= i
        s_exp = 0
        a_idx = []
        for i in range(1, n + 1):
            j = sg[i - 1]
            if j == i - 1:
                s_exp += 1
            else:
                a_idx.append(j - i)
        # block decomposition claimed in the proof
        comp = []
        i = 1
        ok = True
        while i <= n:
            c = sg[i - 1] - i + 1
            if c < 1:
                ok = False
                break
            for r in range(i + 1, i + c):
                if sg[r - 1] != r - 1:
                    ok = False
            comp.append(c)
            i += c
        assert ok and sum(comp) == n, ("block structure fails", n, sg)
        comp = tuple(comp)
        assert comp not in seen, ("two permutations for one composition", n, comp)
        assert s_exp == sum(c - 1 for c in comp)
        assert sorted(a_idx) == sorted(c - 1 for c in comp)
        seen[comp] = sg
    assert len(seen) == 2 ** (n - 1), (n, len(seen))
    assert set(seen) == set(compositions(n))
    print("n=%d: %d permutations with sigma(i)>=i-1 = 2^(n-1); all are block-structured; "
          "bijection with compositions; monomials match" % (n, len(seen)))
