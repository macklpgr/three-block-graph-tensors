"""Rational checks of the endpoint estimates used in Sections 2, 3, 5 and 6.

The mathematical reductions and monotonicity arguments are in the paper.
No numerical approximation, optimization package or floating point is used.
"""
from fractions import Fraction as F


def check(label, *conditions):
    if not all(conditions):
        raise ArithmeticError((label, [i+1 for i, ok in enumerate(conditions) if not ok]))
    print(label, len(conditions), "checks")


def threshold():
    lam = F(1, 8192)
    r = F(1, 90)  # upper bound for sqrt(lam)
    D = 1-r*r
    t = 3*lam
    check("Diameter", lam <= r*r,
          2/(1-r) + 16*r/D + 16*r/D**2 <= F("2.4"),
          F("2.4")/(1-lam) < 3, F("2.4")/(1-F("2.4")*r) < 3,
          1/(2*(1-t)) <= F("0.51"))
    # The comparison coefficient uses eta<=1/12, or <=1/100 for G.
    u = F(1, 12)
    check("Comparison", 2+u <= F("2.1"),
          4*F("2.1") <= 9,
          (1-F("2.1")*u)**2/(2*(1+F("2.1")*u)) > 2*u+2*u*u,
          3+F("8.3")/10+F(2, 1000) <= 4)
    check("Transfer",
          4/(1-t*t) < F("2.1")**2, 4/(1-t*t) < F("4.1"),
          202/(F(1, 2)-102*t) < 450,
          26/(F(1, 2)-14*t) < 54,
          54*(2+F(4, 11)) < 128,
          128*(1+9*lam)+4*54**2*3*F("0.51")*t < 140)
    check("Bootstrap",
          4*F("2.02") < 3**2, 4*F("2.02") <= F("8.1"),
          8*F("2.02") < F("4.1")**2,
          (1+t)/(1-lam-520*lam*(1+t)) < F("1.08"),
          520*F("1.08")*lam*F(7, 4) < F("0.13"),
          F("0.87")*F("6.5")**2 > F("8.1")+F("4.1")*F("6.5"),
          F("1.08")*(F("6.5")+F(9, 26)) < F("7.5"))
    upper = F("5.3")  # sqrt(28)
    check("Two levels",
          F("2.1")*F("7.5") < F("15.8"), F("4.1")*F("7.5")**2 < 231,
          12+F("15.8")+231*lam < 28,
          140*F("0.51")*F("7.5")**2 < 4100,
          28*lam < F("0.01"), 28*29*lam < 1,
          28 < upper**2, 4*upper*(1+28*r) < 28,
          1-4*upper*r > F("0.75"), 3*F("0.75")/2 > 1,
          28*(1+28*r) <= 37, F("0.51")*F("1.08")*F(5, 2) < 4,
          (4+37)*lam <= F(1, 12),
          56*r*(1+28*r) <= 1,
          84*r < 1, 56+29+56*29*lam <= 86,
          16*F("0.51") < 9)
    check("Final comparison",
          8*3*F("0.51")+9*lam < 14,
          5-4-20*lam >= 0,
          5+86+5*86*lam < 92,
          92+14+4100 < 8192,
          29+5*r*(1+29*r) < 30,
          30+14+F(4100,96) < 96)


def fifth_label():
    lam = F(1, 8192)
    eta = 28*lam
    ratio = F(1)/(1-2*lam)
    t = lam*ratio
    # Upper bounds for sqrt(lambda) and sqrt(3/5).
    root, root_beta = F(1, 90), F("0.775")
    R = F("1.33")
    x = F("9.5")
    check("Uniform height error",
          70*3*lam < 1, t == F(1, 8190), ratio <= F("1.001"),
          F("7.5")**2 < 94*F(3, 5),
          root**2 >= lam, F("1.01")*(1+28*root) <= R,
          4*R <= F("5.4"), 8*R <= F("3.3")**2, 8 <= 450,
          F("0.4")-(70+450*F("0.6"))*t > F("0.35"),
          root_beta**2 >= F(3, 5),
          F("0.35")*x*x > F("5.4")+F("3.3")*root_beta*x,
          (F("1.001")*x)**2 <= 94, 140*F("0.51")*94 <= 6712)
    check("Fifth label", F(3,4)+F(3,8) > 1,
          F("15.6")+2*F("2.1")+2+2*eta <= 23,
          23*28 == 644,
          1024-644-1024*644*lam > 0,
          1+1024*lam < 4,
          28*4 == 112, 1024+3*112 == 1360,
          116*lam < F(1,12),
          5+1360+5*1360*lam <= 1366,
          14+1366+6712 == 8092 < 8192)


def isolated():
    s = 1024
    m = F("0.52")
    l = F("2.08")
    bound = 2*l*m*F("2.2")
    check("Isolated scaling",
          1/(2*(1-F(1,32))) < m,
          2/(1-2*m/32) < l,
          2*l*m < F("2.2"),
          bound/(1-bound/s) < 5,
          2*l/(1-2*l*l/s) < F("4.3"))
    q = F("0.6")
    check("Exceptional pair",
          q-q*q/16 > F(1,2),
          (1-q/16-F(1,4))/2 > F(1,3),
          F(1,5)-5*q*q/64 > F("0.17"),
          F("0.17")/3 > q/16,
          F(1,9) > F(1,16),
          (1-F(3,2*s))/16 > F(1,17))
    u = F("4.3")
    check("Finite comparison",
          2*l*u*(1+F(5,17))/s < F(1,17)-F(1,30),
          4/(1-2*m/32)**2 < 5,
          5*u/s <= F(1,45),
          (2+F(5,17*s))/(17*s) <= F(1,5000),
          F(1,45)+F(1,5000)+F(5,45*5000) < F(1,30))


def tree():
    r = F(1, 1024)
    lam = r*r
    t = 3*lam
    eta = F("4.5")*r
    check("Tree estimates", eta < F(1, 100),
          10*lam < r, 2/(1-t*t) < F("1.5")**2,
          10**2*F("4.5") < (22-5*r)**2,
          9/(1-4*F("0.068")) < 13, eta < F("0.068")**2,
          53*(1+9*lam)+13*9+370*r < 200,
          10*11*r < 1, 200+11+(9+54+18*lam)*r < 225,
          F(25*17, 9*16) < 3, 4096*r >= 3)


if __name__ == "__main__":
    threshold()
    fifth_label()
    isolated()
    tree()
    print("PASS")

