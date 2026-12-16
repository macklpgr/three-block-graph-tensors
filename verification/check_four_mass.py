"""Rational enclosures for the four-label constant. Python standard library only."""
from fractions import Fraction as F
from math import factorial


def exp_bounds(x):
    if not 0 <= x <= 2:
        raise ValueError(x)
    lower = sum(x**n / factorial(n) for n in range(21))
    return lower, lower + 2*x**21/factorial(21)


def equation(w):
    t0, t1 = exp_bounds(2*w)
    u0, u1 = exp_bounds(2*(1-w))
    return 2*(1-w)*t0-2*w*u1-1, 2*(1-w)*t1-2*w*u0-1


def main():
    a, b = F("0.098529690"), F("0.098529691")
    if not equation(a)[0] > 0 > equation(b)[1]:
        raise ArithmeticError("Root not enclosed")
    t0, t1 = exp_bounds(2*a)[0], exp_bounds(2*b)[1]
    u0, u1 = exp_bounds(2*(1-b))[0], exp_bounds(2*(1-a))[1]
    e0, e1 = exp_bounds(F(2))
    r0 = u0**2 - t1**2 - 2 - 4*e1*(1-2*a)
    r1 = u1**2 - t0**2 - 2 - 4*e0*(1-2*b)
    c0 = 1/(2*r1+4*(t1+u1))
    c1 = 1/(2*r0+4*(t0+u0))
    if not (9 < r0 < r1 < 10 and e1 < 8 and t1 < 2 and u0 > t1):
        raise ArithmeticError("Parameter bound failed")
    if not F("0.02068705") < c0 <= c1 < F("0.02068706"):
        raise ArithmeticError("Constant not enclosed")
    print("0.098529690 < w < 0.098529691")
    print("9 < R < 10")
    print("0.02068705 < Delta_2 < 0.02068706")
    print("PASS")


if __name__ == "__main__":
    main()
