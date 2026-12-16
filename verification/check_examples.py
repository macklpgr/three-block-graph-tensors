"""Exact checks for the 27-vertex graph, the 29-vertex graph and the lift.

Python 3 standard library only. These finite tests complement the proofs.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product


def check(condition):
    if not condition:
        raise ArithmeticError("Failed identity or inequality")


def quadratic(u):
    a, b, c, d, e, f = ((u >> i) & 1 for i in range(6))
    return (a + a*b + b + c + c*d + d + e + e*f + f) % 2


def clique_size(vertices, links):
    if not vertices:
        return 0
    return 1 + max(clique_size({v for v in vertices & links[u] if v > u}, links)
                   for u in vertices)


def schlafli():
    vertices = {x for x in range(1, 64) if not quadratic(x)}
    links = {u: {v for v in vertices if quadratic(u ^ v)} for u in vertices}
    check(len(vertices) == 27)
    check(all(len(row) == 16 for row in links.values()))
    for i, j in combinations(vertices, 2):
        check(len(links[i] & links[j]) == 8 + 2*(j in links[i]))
    check(clique_size(vertices, links) == 6)
    classes = [{u for u in vertices if (u >> (2*k)) & 3 == 0} for k in range(3)]
    check(all(len(block) == 9 for block in classes))
    cross = [sum(len(links[u] & right) for u in left)
             for left, right in combinations(classes, 2)]
    check(cross == [54, 54, 54] and F(9*54, 4) == F(243, 2))
    # Exact rational upper enclosure for sqrt(2).
    root = F(141422, 100000)
    check(root**2 > 2)
    z = (F(5, 6) - F(4, 9))/4
    check(z == F(7, 72) and 4*(2-root) > root)
    q_bound = root*(1-z) + (2-root)*F(5, 6)
    check(q_bound == (120+5*root)/72 < F(53, 30))
    check(F(216)/q_bound > F(243, 2))
    check(F(49, 200)*(F(16, 9)-q_bound) > F(1, 320))
    print("Middle graph: 27 vertices, 216 edges, degree 16, clique number 6.")
    print("Verified B^2 = 8 I + 2 B + 8 J, crossings (54,54,54) and the SDP separation.")


def weighted():
    L = 64
    q = F(53, 30)
    r = F(57, 1060)
    a = F(9, 10)
    t = a/(2*L)
    D = 1-t*t
    R = (1+a*t)/2
    check(a*a == 1-2*q*r)
    check(R*R-D*D/4 > r*r)
    # Compare all three coefficients in the mass-test polynomial in z.
    check((D, -2*D+4*R, D-4*R+2*q*r) ==
          (1-t*t, 2*t*(a+t), -(a+t)**2))
    weights = (L, F(1, 27), F(1, 27*18*L))
    W = weights[0] + 54*weights[1] + 216*weights[2]
    check(W == 66 + F(1, 144) and F(65)/W > F(98, 100))
    K = L+1+F(1, 4*L)
    mass = (F(L, 2*L+1), F(1, 27*(2*L+1)))
    check(2*mass[0]+27*mass[1] == 1)
    check(4*K*mass[0]*mass[0] == weights[0])
    check(4*K*mass[0]*mass[1] == weights[1])
    check(4*K*mass[1]*mass[1] == F(1, L*27*27))
    gain = L*D+2*R+216*weights[2]*2*r-K
    check(gain == F(19, 4070400))
    print(f"Weighted graph: W={W}, L3=SDP={K}, placement gain={gain}.")


def lift():
    tags = list(product(range(3), repeat=4))
    indices = list(product(range(3), repeat=3))
    labels = list(product(range(2), range(3), range(3)))

    def form(i, v):
        return (v[0]+sum(a*b for a, b in zip(i, v[1:]))) % 3

    for i in indices:
        check(Counter(form(i, v) for v in tags) == {0: 27, 1: 27, 2: 27})
    for i, j in combinations(indices, 2):
        pair = Counter((form(i, v), form(j, v)) for v in tags)
        check(len(pair) == 9 and set(pair.values()) == {9})
    check(len(labels) == 18)
    check(sum(x[:2] == y[:2] for x in labels for y in labels) == 54)
    for L in (1, 64, 1000):
        N, S = 162*L, 26244*L
        check(N % len(tags) == 0)
        check((N*N, 6*N, 54) == (S*L, F(S, 27), F(S, 486*L)))
    print("Lift: all 351 pairs of distinct forms are jointly uniform.")


def small_cuts():
    # Enumerate all labelled cuts of the connected unit-weight example
    # with n=2 and q=10, with 0, 1, or 2 added triangles.
    for add in (0, 1, 2):
        edges = [(i, i+1) for i in range(4)] + [(5, i) for i in range(5)]
        edges += [(1, 6), (6, 7), (7, 2), (3, 8), (8, 9), (9, 4)]
        for i in range(10, 10+2*add, 2):
            edges += [(4, i), (i, i+1), (i+1, 4)]
        n = 10 + 2*add
        scores = {v: sum(v[i] != v[j] for i, j in edges)
                  for v in product(range(2), repeat=n)}
        M = max(scores.values())
        check(M == len(edges)-2-add and M-1 in scores.values())
        opt = [v for v in scores if scores[v] == M]
        check(len(opt) == 2*3**add)
        degree = Counter(i for edge in edges for i in edge)
        free = set()
        for v in opt:
            for i in range(n):
                if scores[v[:i]+(1-v[i],)+v[i+1:]] == M:
                    free.add(i)
        check(free == set(range(10, n)))
        check(all(degree[i] == 2 for i in free))
        check(all((i, i+1) in edges for i in range(10, n, 2)))
        # Flip the first fresh label of each triangle independently.
        base = list(opt[0])
        for i in range(10, n, 2):
            base[i+1] = 1-base[4]
        for bits in product(range(2), repeat=add):
            base[10::2] = bits
            check(scores[tuple(base)] == M)
        blocks = [0,1,0,1,0,2,0,1,0,1] + [1,2]*add
        cross = Counter(tuple(sorted([blocks[i], blocks[j]])) for i, j in edges)
        check(sorted(cross.values()) == [2+add, 3+add, 10+add])
        print(f"Unit example: n=2, terminal triangles={add}, "
              f"M={M}, b={2+add}, g=1, H={add}.")


def sharp_family():
    checked = 0
    for n in [6, 17, 1024, 8000]:
        for k in [0, 1, 3, n, 2*n, 10*n, n*n]:
            b = n+k
            q = (b+1)*n-1
            X = q+k
            check(q >= 5*n and X >= b+1)
            check(q+2*n+1+3*k == b*(b-k)+3*b)
            def normalized_gain(x):
                return F((b*(b+1)-x)**2*(x+b+1-k), x*b*(b+1))
            check(normalized_gain(X) > k*k)
            check(normalized_gain(X+1) == k*k)
            checked += 1
    print("Threshold: exact three-block comparison at and below",
          "the obstruction boundary for", checked, "unit examples.")


if __name__ == "__main__":
    schlafli()
    weighted()
    lift()
    small_cuts()
    sharp_family()
    print("PASS")

