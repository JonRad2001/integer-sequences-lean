"""Finite check for the fourth-root estimate in A372983Quarter.md.

A deadline is represented by (p, q, r), meaning
D*H - D - H + p*D + q*(H-D) + r.
As D >> H-D >> 1, tuple comparison is exact on the eventual regime.
"""

from itertools import product


def states():
    for low in product(range(6), repeat=3):
        if min(low) != 0:
            continue
        for high in product(range(7), repeat=3):
            if min(high) != 0:
                continue
            if low[2] - low[1] + high[1] - high[2] > 2:
                continue
            if all((0, 0) <= (low[j]+high[j]-low[0]-high[0], low[j]-low[0]) <= (1, 0)
                   for j in [1, 2]):
                yield low[0], high[2], low[1], high[0], low[2], high[1]


def verify(initial, d, h, theta, extra):
    x = list(initial)

    def deadline(i):
        l, g = (x[i], x[i-3]) if i % 2 == 0 else (x[i-3], x[i])
        c = l*g - x[i-1] - x[i-2] + 2
        c += (i + theta - (d*h-d-h) - g*d - l*h - c) % 6
        return l+g, l, c

    i = 3
    a, b, c = deadline(i)
    time = a, b, c+extra
    x[i] += 1
    score = 1
    maximum = 1
    for length in range(2, 65):
        time, i = min(
            (max(deadline(j), (time[0], time[1], time[2]+1+(j-i-1) % 6)), j)
            for j in range(6)
        )
        x[i] += 1
        if i % 2:
            score += 1
            maximum = max(maximum, score)
        else:
            x[i-3] -= 1
            score -= 2
        if score < 0:
            return length, maximum
    raise RuntimeError(("unresolved state", initial, d, h, theta, extra))


if __name__ == "__main__":
    initial_states = list(states())
    count = longest = peak = 0
    for z in initial_states:
        for residues in product(range(6), range(6), range(6), (0, 6)):
            size, high = verify(z, *residues)
            count += 1
            longest = max(longest, size)
            peak = max(peak, high)
    print("initial configurations", len(initial_states))
    print("checked starts", count, "max length", longest, "maximum score", peak)
