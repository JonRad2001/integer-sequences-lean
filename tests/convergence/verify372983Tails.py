"""Independent spot checks for the finite transition program check372983Tails.c.

Compile the C helper alongside this file. Then run python -B verify372983Tails.py.
No files are downloaded. The child process computes only local integer transitions.
"""

import os
from pathlib import Path
from random import Random
from subprocess import check_output


PROGRAM = Path(__file__).with_name("check372983Tails" + (".exe" if os.name == "nt" else ""))
STARTS = [(1, 1, 1), (1, 1, 5), (1, 1, 2), (1, 1, 11),
          (1, 5, 5), (1, 7, 8), (1, 2, 8), (4, 4, 5)]
CYCLES = [(0, -2, 0), (0, 0, 0), (2, 6, 2), (4, -2, -2), (0, -2, 2), (2, -4, 0),
          (-4, 0, 2), (4, 0, 0)]


def boundary(s):
    # 2*sqrt(n)+2 = s - 1/2, up to rounding.
    return (2*s-5)**2 // 16


def get_d(w, s):
    assert all(w[i] + w[(i-3)%6] == s for i in [0, 2, 4])
    return tuple(w[i] - w[(i-3)%6] for i in [0, 2, 4])


def direct(s, d):
    s += 12_000_000
    w = [(s+d[0])//2, (s-d[2])//2, (s+d[1])//2,
         (s-d[0])//2, (s+d[2])//2, (s-d[1])//2]
    n, end = boundary(s), boundary(s+1)
    assert get_d(w, s) == d
    while n < end:
        skip = (end-n)//6
        if not skip:
            j = n%6
            w[j] = (n-2+w[j-1]+w[j-2])//w[j-3]+1
            n += 1
            continue
        for offset in range(6):
            j = (n+offset)%6
            z = n+offset-2+w[j-1]+w[j-2]
            expected = z//w[j-3]+1
            if expected != w[j]:
                w[j] = expected
                n += offset + 1
                break
            # This entry stays unchanged while its numerator is strictly
            # smaller than its current value times its denominator.
            skip = min(skip, (w[j]*w[j-3]-z+5)//6)
        else:
            assert skip > 0
            n += 6*skip
    return get_d(w, s+1)


def check_known():
    seen = set()
    for start in STARTS:
        w = [0] + [v+1 for v in start]
        for n in range(4, boundary(361)):
            w.append((n-2+w[-1]+w[-2])//w[-3]+1)
        n = boundary(360)
        final = {i % 6: w[i] for i in range(n-6, n)}
        seen.add(get_d(final, 360))
    assert seen == set(CYCLES)
    print("All eight known starts produce the eight distinct periodic states.")


def check_samples():
    rng = Random(606)
    tests = []
    for _ in range(1200):
        s = rng.randrange(12)
        d = tuple(2*rng.randint(-140, 140)+s%2 for _ in range(3))
        tests.append((s, d))
    for s in range(12):
        for g in [218+s%2, 278+s%2, 412+s%2]:
            for a, b in [(0, 0), (2, 2), (10, 4), (6, 0), (2, 10)]:
                tests.append((s, (g, g-a, g-b)))
                tests.append((s, (-g, -g+a, -g+b)))
    tests += [(0, d) for d in CYCLES]
    payload = "".join(f"{s} {a} {b} {c}\n" for s, (a, b, c) in tests)
    rows = check_output([str(PROGRAM.resolve())], input=payload, text=True).splitlines()
    assert len(rows) == len(tests)
    for (s, d), row in zip(tests, rows):
        result = tuple(map(int, row.split()))
        expected = direct(s, d)
        assert result == expected, (s, d, result, expected)
    print(len(tests), "transitions agree with the independent original recurrence.")


if __name__ == "__main__":
    check_known()
    check_samples()
