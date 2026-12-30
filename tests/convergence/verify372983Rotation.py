"""Independent event check for A372983Rotation.md and A372983Basin.md.

The exact finite proof is in test372983Rotation.py.  This extra program
compares its ordering of events with the original recurrence directly.
It exercises ordinary and resonant ratios in late regular windows.
"""

from collections import Counter
from fractions import Fraction
from random import Random

from test372983Rotation import Certificate, configs


def read_value(data, j, t):
    return (t - 2 + data[j - 1] + data[j - 2]) // data[j - 3] + 1


def direct_next(data, t, theta):
    """Update using the unmodified recurrence and skip only entire identical cycles."""
    while True:
        skip = None
        for offset in range(6):
            i = (t + offset - theta) % 6
            value = read_value(data, i, t + offset)
            if value != data[i]:
                t += offset
                break
            # This slot is unchanged for the next k visits, including this one.
            remaining = data[i]*data[i-3] - (t+offset-2+data[i-1]+data[i-2])
            k = (remaining + 5) // 6
            assert k >= 1
            skip = min(skip, k) if skip is not None else k
        else:
            t += 6 * skip
            continue
        old, data[i] = data[i], value
        diff = value - old
        if diff < 0:
            t += 1
            continue
        assert diff == 1
        future = data.copy()
        for delta in [1, 2, 3]:
            j = (i + delta) % 6
            future[j] = read_value(future, j, t + delta)
        return t, i, future[i-3] - data[i-3]


def inside(region, slope, offset):
    if not region:
        return False
    return region[0] <= (slope, offset) <= region[1]


def verify(concrete, t, theta, d, h, slope, start_region, limit, metrics):
    data = list(concrete)
    annotated = list(concrete)
    cert = Certificate(slope == 2)
    cert.theta = theta
    cert.d0, cert.h0 = d % 6, h % 6
    cert.base = cert.d0 * cert.h0 - cert.d0 - cert.h0
    base = d*h-d-h
    offset = h-slope*d
    last_i, last_t = None, None
    region = start_region
    for _ in range(limit):
        hit, i, change = direct_next(data, t, theta)
        x = tuple(v-(h if j % 2 else d) for j, v in enumerate(annotated))
        if last_i is None:
            if i != 3:
                return False
            last_t = cert.deadline(x, 3)
        else:
            options = []
            for j, u, reg in cert.next_events(x, last_t, last_i, region):
                if inside(reg, slope, offset):
                    options.append((j, u, reg))
            assert len(options) == 1
            j, last_t, region = options[0]
            assert j == i
        assert hit == base + last_t[0]*d + last_t[1]*h + last_t[2]
        assert data[i] == annotated[i] + 1
        if i % 2 == 0:
            assert change in ([-1, -2] if slope == 2 else [-1])
            v = (annotated[i]+1)*(annotated[i-3]-2) - hit - 1
            v -= annotated[(i+1) % 6] + annotated[(i+2) % 6]
            assert (change == -2 and v >= 1) or (change == -1 and v <= 2)
        else:
            assert change == 0
        annotated[i] += 1
        annotated[i-3] += change
        metrics[(bool(i % 2), change)] += 1
        last_i, t = i, hit + 1
    return True


def seeds(slope, rng, wanted):
    accepted = 0
    candidates = list(configs(slope == 2))
    for _ in range(50_000):
        z, region = rng.choice(candidates)
        d = 10**8 + rng.randrange(120)
        h = int(slope*d) + rng.randrange(-18, 19)
        theta = rng.randrange(6)
        if not inside(region, slope, h-slope*d):
            continue
        tup = [v+(h if i%2 else d) for i, v in enumerate(z)]
        first = min(tup[i]*tup[i-3]-tup[i-1]-tup[i-2]+2 for i in range(6))
        t = first - 12
        if any(read_value(tup, (s-theta) % 6, s) != tup[(s-theta)%6] for s in range(t-6, t)):
            continue
        if verify(tup, t, theta, d, h, slope, region, 56, stats):
            accepted += 1
            if accepted == wanted:
                return
    raise RuntimeError(("too few starts", slope, accepted))


if __name__ == "__main__":
    rng = Random(606)
    stats = Counter()
    ratios = [Fraction(101, 100), Fraction(7, 6), Fraction(4, 3), Fraction(3, 2),
              Fraction(8, 5), Fraction(5, 3), Fraction(19, 10), Fraction(2)]
    for ratio in ratios:
        seeds(ratio, rng, 24)
    assert sum(stats.values()) == len(ratios) * 24 * 56
    print(len(ratios) * 24, "regular windows checked")
    print(sum(stats.values()), "events", sorted(stats.items()))
