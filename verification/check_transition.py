"""Integer and rational regressions for the comparison in Theorem 4.1.

Precompute cuts up to reversal and partitions up to colour permutation.
Optimal subcubes are tested by bit masks, independently of the scores.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product


@lru_cache(None)
def templates(n):
    edges = list(combinations(range(n), 2))
    cuts = [tuple(k for k, (i, j) in enumerate(edges) if (v >> i ^ v >> j) & 1)
            for v in range(1 << (n-1))]
    degrees = [tuple(k for k, e in enumerate(edges) if i in e) for i in range(n)]
    all_bits = (1 << n)-1

    def bit(v):
        return 1 << (min(v, v ^ all_bits))

    # For each fixed colouring, the mask contains every completion.
    cubes = {}
    for free in range(1 << n):
        for v in range(1 << n):
            key = free, v & ~free
            cubes[key] = cubes.get(key, 0) | bit(v)
    parts = []
    for c in product(range(3), repeat=n):
        if any(c[i] > 1+max(c[:i], default=-1) for i in range(n)):
            continue
        groups = [sum(1 << i for i in range(n) if c[i] == a) for a in range(3)]
        rows = [[], [], []]
        for k, (i, j) in enumerate(edges):
            if c[i] != c[j]:
                rows[3-c[i]-c[j]].append(k)
        # For each potential free block, colour one other block 1 and the rest 0.
        labels = [(groups[a], cubes[groups[a], groups[(a+1) % 3]]) for a in range(3)]
        parts.append((rows, labels))
    assert len(parts) == {4: 14, 5: 41}[n]
    return degrees, cuts, list(cubes.items()), parts


def verify(row, n=4):
    degrees, cuts, cubes, parts = templates(n)
    W = sum(row)
    values = [sum(row[i] for i in cut) for cut in cuts]
    M = max(values)
    b = W-M
    if not b:
        return None
    g = min(b, M-max(c for c in values if c < M))
    optimal = sum(1 << j for j, c in enumerate(values) if c == M)
    degree = [sum(row[i] for i in inc) for inc in degrees]
    free = {mask for (mask, fixed), cube in cubes if cube & optimal == cube}
    mass = {mask: sum(d for i, d in enumerate(degree) if mask >> i & 1)
            for mask in free}
    H2 = max(mass.values())
    assert H2 % 2 == 0
    H = H2//2
    assert H <= b and M >= 2*H
    base = F(H*H, M-H)
    E = F(0)
    if M > 2*g:
        r = min(b, F(M, 2)-g)
        X = M-r-g
        E = F(max(0, r*(r+g)-g*X)**2, X*r*(r+g))
    threshold = F(b*(b-H), g)+3*b+g
    inside = W >= threshold or b*(b-H) <= g*g
    if inside:
        assert E <= base

    scores = {}
    for rows, labels in parts:
        x, y, z = key = tuple(sorted((sum(row[i] for i in line) for line in rows),
                                     reverse=True))
        if key not in scores:
            gain = F(max(0, (x+y)*z-x*y)**2, x*y*z) if z else F(0)
            scores[key] = gain-4*(M-x-y)
        score = scores[key]
        if x+y < M:
            assert score < E
        elif y > z:
            assert score <= E
            if score == E > 0:
                assert key == (X, r+g, r)
        else:
            assert score <= base
        if inside and H and score == base:
            if y == z:
                assert key == (M-H, H, H)
                assert any(mass.get(mask) == H2 and cube & optimal == cube
                           for mask, cube in labels)
            else:
                assert W == threshold and key == (M-b-g, b+g, b)
                assert x+y+z == W
    best = max(scores.values())
    assert base <= best <= max(base, E) and scores[M-H, H, H] == base
    if inside:
        assert best == base
    winners = {key for key, score in scores.items() if score == best}
    return W, M, g, H, M+best/4, winners, inside, threshold, E


def small_graphs():
    counts = Counter()
    for n, size in ((4, 6), (5, 3)):
        tested = eligible = 0
        for row in product(range(size), repeat=n*(n-1)//2):
            data = verify(row, n)
            if data is None:
                continue
            tested += 1
            W, M, _, _, _, _, inside, threshold, _ = data
            if inside:
                eligible += 1
                counts["below floor"] += threshold <= W < 4*(W-M)
                counts["below threshold"] += W < threshold
        counts["tested"] += tested
        counts["eligible"] += eligible
        print(f"{n} vertices, weights 0 to {size-1}: {tested} nonbipartite,"
              f" {eligible} satisfy the criterion.")
    print(counts["tested"], "comparisons,", counts["eligible"], "inside the theorem,",
          counts["below floor"], "with W_* <= W < 4b and", counts["below threshold"],
          "with W < W_*.")


def book(b, h, g, x):
    # Edge order AB, AC, AD, BC, BD, CD. Scale rational spines to integers.
    x = F(x)
    d = x.denominator
    data = verify((x.numerator, h*d, (b-h+g)*d, h*d, (b-h)*d, 0))
    W, M, gap, H, best, winners, _, threshold, E = data
    assert (W-M, gap, H) == (d*b, d*g, d*h)
    assert M == (x+b+g)*d and x >= b+g
    base = F(H*H, M-H)
    assert 4*(best-M) == max(base, E)
    if W < threshold:
        assert E > base
    if W == threshold and h:
        assert winners == {(M-H, H, H), (d*x, d*(b+g), d*b)}
    return best/d


def books():
    cases = 0
    for b in range(1, 17):
        for h in range(b+1):
            for g in range(1, b+1):
                x0 = b+F(b*(b-h), g)
                for x in sorted({b+g, b+g+1, x0-1, x0-F(1, 3), x0,
                                 x0+F(1, 3), x0+1}):
                    if x >= b+g:
                        book(b, h, g, x)
                        cases += 1
    assert book(6, 5, 2, 9) == F(841, 48)
    assert book(6, 5, 2, 8) == F(50, 3) > 16+F(25, 44)
    print(cases, "four-vertex books, including rational boundary perturbations.")


def regressions():
    W, M, g, H, _, _, inside, threshold, _ = verify((3, 6, 3, 1, 2, 1))
    b = W-M
    assert (W, M, g, H, threshold) == (16, 12, 4, 3, 17)
    assert b*(b-H) == 2**2 and b*(b-H)//2+3*b+2 == W and inside
    # Two triangles sharing one vertex. The old floor excluded the tie at W=23.
    data = verify((4, 1, 5, 5, 3, 0, 0, 0, 0, 5), 5)
    assert data[:7] == (23, 17, 2, 5, F(841, 48), {(12, 5, 5), (9, 8, 6)}, True)
    print("Gap choice and both W=23 boundary examples passed.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    regressions()
    books()
    small_graphs()
    print("PASS")
