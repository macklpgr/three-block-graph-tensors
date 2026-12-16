"""Exact finite check of the five-vertex example in Section 4.

Every graph calculation uses fractions. Radicals are enclosed from both
sides using integer square roots on a grid of mesh 10^(-42).
"""
from fractions import Fraction as F
from itertools import combinations, product
from math import isqrt


def require(test, label):
    if not test:
        raise ArithmeticError(label)


def root(x):
    require(x >= 0, "Square root domain")
    scale = 10**42
    j = isqrt(x.numerator*scale**2 // x.denominator)
    return F(j, scale), F(j+1, scale)


def score3(edges, colors):
    totals = {(0, 1): F(0), (0, 2): F(0), (1, 2): F(0)}
    for (i, j), wt in edges.items():
        pair = tuple(sorted((colors[i], colors[j])))
        if pair[0] != pair[1]:
            totals[pair] += wt
    z, y, x = sorted(totals.values())
    if not z:
        return x+y
    return x+y+max(0, (x+y)*z-x*y)**2 / (4*x*y*z)


def verify(m):
    n, delta = m*m, F(1, m)
    Q = F(n*n, 3)+F(n*m, 250)
    # A=0, B=1, i=2, j=3, k=4.
    edges = {(0, 1): Q, (2, 3): F(1, 2)}
    for v in (2, 3, 4):
        edges[0, v] = F(n, 3) - F(v == 4, 2)
        edges[1, v] = F(n, 3) + F(1 if v != 4 else -1, 2)
    labels = range(5)
    cut = {p: score3(edges, p) for p in product(range(2), repeat=5)}
    M, second = sorted(set(cut.values()), reverse=True)[:2]
    require(M == Q+n+F(1, 2) and M-second == 1 and
            sum(edges.values())-M == n, "Cut data")
    degree = [sum(v for ij, v in edges.items() if i in ij) for i in labels]
    H = 0
    for bits in product(range(2), repeat=5):
        for active in product(range(2), repeat=5):
            if all(v == M for p, v in cut.items()
                   if all(active[i] or p[i] == bits[i] for i in labels)):
                H = max(H, sum(degree[i]*active[i] for i in labels)/2)
    require(H == F(2*n, 3), "Free degree")
    target = M + H*H/(4*(M-H))
    require(max(score3(edges, p) for p in product(range(3), repeat=5)) == target,
            "243 labeled partitions")

    # Bounds for the unscaled Euclidean distances.
    t2, d0 = F(2, n*n), F(1, 4)
    si2 = F(27, 1024)       # sin(phi)^2
    cost = root(1-si2)
    x = {2: F(1, 3), 3: F(1, 3), 4: F(1, 3)+F(3, 8)*d0*delta}
    L = {2: F("0.251")*d0, 3: F("0.251")*d0, 4: F("0.1")*d0}
    X, Y, s = {}, {}, {}
    lower = {(0, 1): F(1)}
    for v in x:
        a = x[v]*(1-x[v])
        s[v] = root(t2*(a-L[v]*delta))
        X[v] = tuple(sorted(x[v]+(2*x[v]-1)*z for z in s[v]))
        Y[v] = tuple(root(4*a*z*(1+z))[r] for r, z in enumerate(s[v]))
        lower[0, v] = x[v]+s[v][0]
        lower[1, v] = 1-x[v]+s[v][0]
        require(max(x[v], 1-x[v])+s[v][1] < F("0.7"), "One anchor")
    for i, j in combinations(x, 2):
        if (i, j) == (2, 3):
            lo = root(4*Y[i][0]**2*si2)[0]
            hi = root(4*Y[i][1]**2*si2)[1]
        else:
            r = X[j][0]-X[i][1]
            R = X[j][1]-X[i][0]
            require(0 < r <= R, "First coordinate order")
            lo = root(r*r+Y[i][0]**2+Y[j][0]**2-2*Y[i][1]*Y[j][1]*cost[1])[0]
            hi = root(R*R+Y[i][1]**2+Y[j][1]**2-2*Y[i][0]*Y[j][0]*cost[0])[1]
        threshold = delta*(root(L[i])[0]+root(L[j])[0])**2
        require(0 <= lo <= hi < min(threshold, F("0.001")), "Two middle sites")
        lower[i, j] = lo
    # One anchor costs at most 0.7 + 2*0.001. With both anchors,
    # pair bounds above give the test by the inequality in the paper.
    score = (1-t2)*sum(lower[pair]*wt for pair, wt in edges.items())
    certified = (score-target)*10**10
    require(certified > 1, "Strict excess")
    print(f"n={n}: 32 cuts and 243 partitions checked, g=1, H=2n/3.")
    print("All pair inequalities passed. Certified excess over L3 greater than",
          str(certified.numerator//certified.denominator) + "/10^10.")


if __name__ == "__main__":
    verify(10000)
    verify(100000)
    print("PASS")
