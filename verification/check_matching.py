"""Exact small-instance tests for the component reduction in Section 3.5.

Vertex 4 is outside I. The two shores of I are {0,1} and {2,3}.
Integer flows are enumerated directly, independently of a max-flow solver.
"""
from fractions import Fraction as F
from itertools import product


def maximum_pairing(edges, caps):
    best = 0
    pairing = {}
    ranges = [range(1 + min(caps[i], caps[j])) for i, j in edges]
    for values in product(*ranges):
        if sum(values) <= best:
            continue
        left = list(caps)
        for (i, j), z in zip(edges, values):
            left[i] -= z
            left[j] -= z
        if min(left) >= 0:
            best = sum(values)
            pairing = dict(zip(edges, values))
    # Independent sets computed without using the pairing.
    independent = max(sum(c*b for c, b in zip(caps, bits))
                      for bits in product(range(2), repeat=4)
                      if not any(bits[i] and bits[j] for i, j in edges))
    assert best == sum(caps[:4])-independent
    return pairing


def test_mixture(caps, flow, keep):
    total = sum(caps)
    beta = keep*F(caps[4]+sum(flow.values()), total)
    if not beta:
        return 0
    # Each component has a number, labels of equal mass, and a total mass.
    left = list(map(F, caps))
    components = []
    for pair, z in flow.items():
        if z:
            for i in pair:
                left[i] -= z*keep
            components.append((F(1, 2), pair, 2*z*keep/total))
    if caps[4]:
        components.append((F(1), (4,), keep*caps[4]/total))
        left[4] -= keep*caps[4]
    components.extend((F(0), (i,), m/total) for i, m in enumerate(left) if m)
    assert sum(s*w for s, _, w in components) == beta
    # Peel off one- or two-component laws of mean beta.
    weights = [w for _, _, w in components]
    marginals = [F(0)]*5
    count = 0
    while any(weights):
        active = [i for i, w in enumerate(weights) if w > 0]
        i = min(active, key=lambda k: components[k][0])
        j = max(active, key=lambda k: components[k][0])
        a, b = components[i][0], components[j][0]
        assert a <= beta <= b
        if a == beta or b == beta:
            law = {i if a == beta else j: F(1)}
        else:
            law = {i: (b-beta)/(b-a), j: (beta-a)/(b-a)}
        assert sum(law.values()) == 1
        assert sum(components[k][0]*p for k, p in law.items()) == beta
        assert sum(len(components[k][1]) for k in law) <= 3
        # In the joint test L is the low height bound. Verify that its
        # total coefficient is at most 3*beta, also for a repeated label.
        u = sum(p for k, p in law.items() if not components[k][0])
        assert u <= 1-beta and 1-u <= 2*beta
        assert 1-u+u*beta <= 3*beta
        assert u*(1-beta) <= (1-beta)**2
        scale = min(weights[k]/p for k, p in law.items())
        for k, p in law.items():
            weights[k] -= scale*p
            labels = components[k][1]
            for v in labels:
                marginals[v] += scale*p/len(labels)
        count += 1
    assert marginals == [F(c, total) for c in caps]
    return count


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable Python assertions")
    instances = laws = 0
    for mask in product(range(2), repeat=4):
        edges = [e for e, bit in zip(product((0, 1), (2, 3)), mask) if bit]
        for caps in product(range(3), repeat=5):
            if not sum(caps):
                continue
            flow = maximum_pairing(edges, caps)
            instances += 1
            for keep in (F(1), F(1, 2)):
                laws += test_mixture(caps, flow, keep)
    print(instances, "graph and capacity combinations. Independent-set duality checked.")
    print(laws, "component laws. Mean, support, height coefficients and marginals checked.")
    print("PASS")
