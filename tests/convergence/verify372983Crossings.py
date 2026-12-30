"""Independent finite tests for the limiting argument in A372983Convergence.md.

The sole recurrence kernel is the original floor division. No C helper or
precomputed transition data are used. Synthetic starting windows at N = m^2
test the local laws, which use only the recurrence after that window.
These are finite consistency tests and do not replace the limit proof.
"""

from fractions import Fraction as F
from itertools import product
from math import isqrt, sqrt


def slot(gap, m):
    """floor(m X(gap)) using integer arithmetic, even for negative gaps."""
    u = F(gap)
    a, b = u.numerator*m, u.denominator
    return (a+isqrt(a*a+4*m*m*b*b))//(2*b)


def start(x, y, z, m):
    # Physical slots are A,c,B,a,C,b. Oriented active places are A,c,B.
    w = [slot(u, m) for u in (x, -y, z)]
    N = m*m
    for i in range(3, 6):
        w.append(1+(N+i-2+w[i-1]+w[i-2])//w[i-3])
    return w


def advance(w, n, limit, skip=True, crossing=False):
    """Walk full blocks of six, optionally skipping blocks with no changes."""
    assert (limit-n) % 6 == 0
    while n < limit:
        blocks = (limit-n)//6 if skip else 1
        for i in range(6):
            numerator = n+i-2+w[i-1]+w[i-2]
            denominator = w[i-3]
            value = 1+numerator//denominator
            if value != w[i]:
                blocks = 1
                w[i] = value
            elif blocks > 1:
                # The same division will still hold for shifts of 6*j
                # precisely while the numerator is < value * denominator.
                blocks = min(blocks, (value*denominator-numerator+5)//6)
        assert blocks >= 1
        n += 6*blocks
        if crossing and w[4]-w[1] <= w[2]-w[5]:
            return n
    return n


def check_skip():
    total = 0
    for m in (31, 92, 361):
        n = m*m+6
        for x, y, z in product((-1, 0, 1), repeat=3):
            u = start(x, y, z, m)
            v = u.copy()
            advance(u, n, n+6000, skip=False)
            advance(v, n, n+6000, skip=True)
            assert u == v, (u, v)
            total += 6000
    print("Ordinary iteration and block skipping agree over", total, "positions.")


def regular_speed(u, beta):
    """Only sample isolated strict first returns away from equalities."""
    X = (u+sqrt(u*u+4))/2
    Y = 1/X
    if X-beta < .04:
        return None
    for p in range(1, 9):
        q = int(p*Y/X)
        D = p*Y-q*X
        if D < .02 or D > X-.02 or abs(D-X+beta) < .02:
            return None
        if D < X-beta:
            return p, q, p/D
    return None


def check_rates():
    # The sample is deliberately restricted to regular interior points.
    m = 10**10
    N = m*m
    duration = 1800*m
    cases = 0
    kinds = set()
    error = 0.
    for i, j, k in product(range(-7, 8), repeat=3):
        if not i > j > k or 0 in (i, j, k):
            continue
        x, y, z = (F(t, 20) for t in (i, j, k))
        rates = [regular_speed(float(u), float(v))
                 for u, v in ((x, y-z), (-y, x-z), (z, x-y))]
        if any(r is None for r in rates):
            continue
        w = start(x, y, z, m)
        warm = N+6
        warm = advance(w, warm, warm+60*m)
        earlier = w.copy()
        advance(w, warm, warm+duration)
        for t, (p, q, rate) in enumerate(rates):
            observed = (w[t]-earlier[t])/1800
            error = max(error, abs(observed-rate)/rate)
            assert abs(observed-rate)/rate < .01, (i, j, k, t, rate, observed)
            kinds.add((p, q))
            cases += 1
    assert cases >= 200
    print("Local active-slot rates checked", cases, "return types", sorted(kinds),
          "largest relative discrepancy %.6f" % error)


def energy10(a, b):
    return 20*a*a+10*b*b-7*max(a, 0)*min(max(a, 0), max(-b, 0))


def check_arcs():
    # Compare one full turn with the proposed contact potential. The two
    # crossing coordinates at the end are averaged to handle overshoot.
    pairs = [(F(a, 10), F(a-h, 10)) for a in range(-9, 10, 2)
             for h in (2, 4, 6, 9, 12, 16, 25)]
    pairs.extend((F(a, 100), F(b, 100)) for a, b in
                 [(0, -48), (5, -46), (11, -42), (10, -80), (45, -35),
                  (70, -50), (-8, -102), (0, -100), (100, -100), (200, -200)])
    count = 0
    worst = F(0)
    for m in (5000, 16000):
        for a, b in pairs:
            N = m*m
            w = start(a, a, b, m)
            stop = N+6+6*((N+5)//6)
            n = advance(w, N+6, stop, crossing=True)
            assert n < stop
            c2, d2 = 2*(w[0]-w[3]), w[4]-w[1]+w[2]-w[5]
            ratio = F(energy10(-d2, -c2), 4*n*energy10(a, b))
            assert ratio < 1, (m, a, b, float(ratio))
            worst = max(worst, ratio)
            count += 1
    print("Direct contact transitions", count, "largest final/initial ratio %.6f" % float(worst))


if __name__ == "__main__":
    check_skip()
    check_rates()
    check_arcs()
