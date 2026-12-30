"""Exact finite part of the proof in A372983Rotation.md.

Python 3.11+, standard library only.  The two cases treat 1 < H/D -> lambda < 2
and H/D -> 2. A tuple x is ordered as A, c, B, a, C, b.  Capital letters
are the three lows and lower-case letters are their opposite highs.  x stores
only the integer offsets from D for lows and from H for highs.

A deadline (a,b,c) represents D*H-D-H+a*D+b*H+c.  Bounds on H as a
function of D are ordered lexicographically by (slope, intercept).  The two
infinities are only order sentinels.  All finite calculations are exact.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import product
from math import ceil, floor, inf


@cache
def frac(a, b=1):
    return Fraction(a, b)


def sub(t, u):
    return t[0] - u[0], t[1] - u[1], t[2] - u[2]


def shift(t, k):
    return t[0], t[1], t[2] + k


def advance(x, j, drop=1):
    y = list(x)
    y[j] += 1
    if j % 2 == 0:
        y[j-3] -= drop
    return tuple(y)


def configs(endpoint):
    """The first high event is at a, opposite A, after a cyclic rotation."""
    radius = 2 if endpoint else 3
    for low in product(range(radius + 1), repeat=3):
        if min(low) != 0:
            continue
        for high in product(range(2 * radius + 2), repeat=3):
            if min(high) != 0:
                continue
            # A high at a requires (C-B) + (b-c) <= 2.
            if low[2] - low[1] + high[1] - high[2] > 2:
                continue
            # Relative to A*a, both other products are between zero and D
            # above A*a at leading order. Thus 0 <= dl*lambda+dh <= 1.
            left, right = frac(2 if endpoint else 1), frac(2)
            for i in [1, 2]:
                dl, dh = low[i] - low[0], high[i] - high[0]
                if dl == 0:
                    if dh not in [0, 1]:
                        right = frac(0)
                else:
                    a, b = sorted((frac(-dh, dl), frac(1-dh, dl)))
                    left, right = max(left, a), min(right, b)
            if left > right or (not endpoint and (right <= 1 or left >= 2)):
                continue
            x = (low[0], high[2], low[1], high[0], low[2], high[1])
            yield x, ((left, -inf), (right, inf))


class Certificate:
    def __init__(self, endpoint):
        self.endpoint = endpoint
        self.nodes = 0
        self.max_depth = 0
        self.max_deficit = 0
        self.terminations = Counter()

    def restrict(self, region, ineq):
        """Intersect with a*D+b*H+c >= 0, keeping every possible infinite path."""
        a, b, c = ineq
        if b == 0:
            return region if a > 0 or (a == 0 and c >= 0) else None
        lower, upper = region
        slope = frac(-a, b)
        if b > 0:
            lower = max(lower, (slope, frac(-c, b)))
        else:
            upper = min(upper, (slope, frac(-c, b)))
        if lower[0] < upper[0]:
            return lower, upper
        if lower > upper:
            return None
        if not self.endpoint and not (1 < lower[0] < 2):
            return None
        if lower[1] == -inf or upper[1] == inf:
            return lower, upper
        # The limiting slope is now forced. Check q*H-p*D modulo 6.
        p, q = lower[0].as_integer_ratio()
        zmin, zmax = ceil(lower[1]*q), floor(upper[1]*q)
        zmin += (q*self.h0-p*self.d0-zmin) % 6
        return (lower, upper) if zmin <= zmax else None

    def deadline(self, x, i):
        l, h = (x[i], x[i-3]) if i % 2 == 0 else (x[i-3], x[i])
        c = l*h - x[i-1] - x[i-2] + 2
        adjust = (i+self.theta-self.base-h*self.d0-l*self.h0-c) % 6
        return h, l, c + adjust

    def next_events(self, x, t, i, region):
        """An update is due at the first eligible slot at or beyond its deadline."""
        times = [self.deadline(x, j) for j in range(6)]
        # First resolve the next six actual slots, including overdue deadlines.
        for k in range(1, 7):
            j = (i+k) % 6
            u = shift(t, k)
            yes = self.restrict(region, sub(u, times[j]))
            if yes:
                yield j, u, yes
            region = self.restrict(region, shift(sub(times[j], u), -1))
            if not region:
                return
        # All six deadlines are later. Their residues are distinct.
        for j in range(6):
            w = region
            for k in range(6):
                if k == j:
                    continue
                w = self.restrict(w, shift(sub(times[k], times[j]), -1))
                if not w:
                    break
            if w:
                yield j, times[j], w

    def visit(self, x, i, t, region, nlow, nhigh, recent=()):
        """All feasible developments must reach nonpositive deficit promptly."""
        self.nodes += 1
        depth = nlow + nhigh
        self.max_depth = max(self.max_depth, depth)
        if self.endpoint:
            elapsed = t[0] + 2*t[1] - self.start
            deficit = 4*(1+elapsed) - 5*nlow
        else:
            deficit = nhigh - 2*nlow
        self.max_deficit = max(self.max_deficit, deficit)
        if deficit <= 0:
            self.terminations[depth] += 1
            return
        if depth >= 64:
            raise RuntimeError(("unresolved path", x, t, region, nlow, nhigh))
        for j, u, w in self.next_events(x, t, i, region):
            if j % 2:
                # A high cannot rise three steps after the opposite low rose.
                # Three recent low events include every low in the last three slots.
                for a, b in recent:
                    if abs(j-a) == 3:
                        w = self.restrict(w, shift(sub(u, b), -4))
                        if not w:
                            break
                if w:
                    self.visit(advance(x, j), j, u, w, nlow, nhigh+1, recent)
            elif not self.endpoint:
                self.visit(advance(x, j), j, u, w, nlow+1, nhigh)
            else:
                # The high that will be read three positions later may fall
                # by one or two. In the intervening two positions the current
                # predicted entries can increase by a total of 0, 1 or 2.
                l, h = x[j], x[j-3]
                residual = sub((h-2, l+1, (l+1)*(h-2)-1-x[(j+1)%6]-x[(j+2)%6]), u)
                two = self.restrict(w, shift(residual, -1))
                one = self.restrict(w, sub((0, 0, 2), residual))
                new_recent = ((j, u),) + recent[:2]
                if two:
                    self.visit(advance(x, j, 2), j, u, two, nlow+1, nhigh, new_recent)
                if one:
                    self.visit(advance(x, j, 1), j, u, one, nlow+1, nhigh, new_recent)

    def verify(self):
        cases = list(configs(self.endpoint))
        starts = 0
        for x, region in cases:
            for d0, h0, theta in product(range(6), repeat=3):
                self.d0, self.h0, self.theta = d0, h0, theta
                self.base = d0*h0 - d0 - h0
                for extra in [0, 6]:
                    t = shift(self.deadline(x, 3), extra)
                    starts += 1
                    self.start = t[0] + 2*t[1]
                    self.visit(advance(x, 3), 3, t, region, 0, 1)
        result = len(cases), starts, self.nodes, self.max_depth, self.max_deficit
        print("lambda = 2" if self.endpoint else "1 < lambda < 2", result, flush=True)
        return result


if __name__ == "__main__":
    first = Certificate(False).verify()
    endpoint = Certificate(True).verify()
