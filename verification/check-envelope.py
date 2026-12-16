"""Rigorous two-variable certificate for the 95% cut bound. Standard Python 3 only.

Every operation uses integers and fractions. Upper square roots round
outward. A box is accepted only by a strict contradiction. Failed boxes
subdivide into four until a hard error would be raised at depth 16.
"""
from fractions import Fraction as F
from math import isqrt
from collections import Counter

SCALE = 10**6

def upper_sqrt(x):
    assert x >= 0
    return F(1 + isqrt(x.numerator*SCALE**2 // x.denominator), SCALE)

def pair(a,b,c):
    return max(a,upper_sqrt(max(F(0),b-c)))

def exclude(bounds,q0,q1,h0,h1):
    t,m0,tau,theta,b0,chi = bounds
    need = 1 - upper_sqrt((1-h0)*(2+q1*(1+h0)))/2
    A = (1+q1*h1)/2
    if chi < 1:
        A = min(A,q1*h1/(1-chi))

    def transfer(h):
        return 2*upper_sqrt(t*h)-t*h

    k = min(F(1,2),transfer(h1))
    ell = min(F(1,2),transfer(1-q0*(1-h1)),
              (theta+upper_sqrt(theta**2+4*theta*q1*h1))/2)

    for _ in range(10):
        A = min(A,ell+q1*h1)
        if A <= 0:
            return True
        scale = theta*A
        ell = min(ell,upper_sqrt(scale),chi*A)
        if q0 > 0:
            k = min(k,upper_sqrt(scale/q0),chi*A/q0)

        # xi,xj are lower bounds. k,ell and A are upper bounds.
        xi = m0*q0*(1-k)/A
        xj = m0*(1-ell)/A
        if xi > 1 or xj > 1 or (1-xi)*k+(1-xj)*ell < need:
            return True
        required = need/(1-min(xi,xj))

        # Two choices of the relative mass placed at the test pair.
        u = q0*(1-k)+(1-ell)
        combo = min(q1*k+ell,
                    pair(2*scale,scale*(1+q1*(2-h0)),b0*u*u))
        if q0 > 0:
            s = pair(scale*(1+1/q0),scale*(1/q0+2-h0),
                     b0*q0*(2-k-ell)**2)
            if s < required:
                return True
            combo = min(combo,s)
        if combo < q0*required:
            return True
        if q1 < 1:
            ell = min(ell,(combo-q0*required)/(1-q1))

        A = min(A,(1+max(q0*(2*h1-1),q1*(2*h1-1))+combo)/2)
        g = q0*(1-h1)-combo
        if g > 0:
            # Smaller root of (q-A)(1-A) = ((1-tau)g/tau) A.
            x = q1+1+g*(1-tau)/tau
            lower_root = max(0,upper_sqrt(x*x-4*q1)-F(1,SCALE))
            A = min(A,2*q1/(x+lower_root))
    return False

def certify(left,right,adaptive=False):
    b0 = left**2/(1-left**2)
    if adaptive:
        assert F(1,36) <= left < right <= F(1,5)
        def num(t):
            return 19*t*t+F(1,72)
        def clip(t):
            return num(t)/(1-t*t)
        theta = 2*right**2/num(right)
        chi = left*(1+left)/num(left)
    else:
        assert F(0) <= left < right <= F(1,22)
        def clip(t):
            return t/(1-t)
        theta = 2*right/(1+right)
        chi = F(1)
    bounds = (right,clip(left)/2,clip(right),theta,b0,chi)
    assert bounds[2] < 1
    sizes = Counter()
    def recurse(q0,q1,h0,h1,depth):
        if exclude(bounds,q0,q1,h0,h1):
            sizes[depth] += 1
            return
        if depth >= 16:
            raise ValueError("Unresolved box", left,right,q0,q1,h0,h1)
        qm,hm = (q0+q1)/2,(h0+h1)/2
        for i,j in ((q0,qm),(qm,q1)):
            for u,v in ((h0,hm),(hm,h1)):
                recurse(i,j,u,v,depth+1)
    recurse(F(0),F(1),F(0),F(1),0)
    print(f"{left} to {right}, adaptive={adaptive}: "
          f"{sum(sizes.values())} boxes, maximum depth {max(sizes)}")
    return sum(sizes.values())

if __name__ == "__main__":
    total = 0
    for adaptive, denominators in (
        (False,[0,28,25,24,23,22]),
        (True,[36,25,20,17,16,15,14,13,12,11,10,9,8,6,5])):
        for i,j in zip(denominators,denominators[1:]):
            total += certify(F(1,i) if i else F(0),F(1,j),adaptive)
    print("Certified boxes",total)
