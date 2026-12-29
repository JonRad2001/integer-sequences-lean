"""Independent reproducibility check for OEIS A382822. Python 3.10+.

Usage: python -B test382822.py
Optional argument: --terms 2000000
No network access by default. --oeis additionally reads the public OEIS table.
"""
import argparse
from itertools import count, islice
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen


def by_rule():
    """Follow the definition one term at a time."""
    least = 2
    current = 1
    used = set()
    while True:
        assert current > 0 and current not in used
        used.add(current)
        yield current
        if current % 2:
            while least in used:
                least += 2
            current = least
        elif current // 2 not in used:
            current //= 2
        else:
            current = 3 * (current // 2)


def split_even(e):
    u = 0
    q = e
    while q % 2 == 0:
        q //= 2
        u += 1
    return u, q


def end(e):
    """Last index, counted from 1, of the block starting at e."""
    assert e > 0 and e % 2 == 0 and e % 3
    return e + 2 - e.bit_count() + (e // 3).bit_count()


def by_blocks():
    yield 1
    last = 1
    for e in count(2, 2):
        if e % 3 == 0:
            continue
        u, q = split_even(e)
        assert end(e) == last + u + 1
        for i in range(u):
            yield 2**(u-i) * 3**i * q
        yield 3**(u - (q != 1)) * q
        last = end(e)


def position(x):
    """Inverse permutation. No preceding terms are required."""
    if x == 1:
        return 1
    r, q = split_even(x)
    s = 0
    while q % 3 == 0:
        q //= 3
        s += 1
    if r:
        e = 2**(r+s) * q
        return end(e) - r
    return end(2**(s + (q != 1)) * q)


def fixed(x):
    if x % 2:
        return x in (1, 3)
    if x % 3 == 0:
        return False
    u, _ = split_even(x)
    return 2 + (x // 3).bit_count() == u + x.bit_count()


def table():
    file = Path(__file__).parent / "cache" / "A382822terms.txt"
    if file.exists():
        t = file.read_text(encoding="utf-8-sig")
    else:
        with urlopen("https://oeis.org/A382822/b382822.txt", timeout=30) as f:
            t = f.read().decode("utf-8-sig")
    rows = (l.split() for l in t.splitlines() if l.strip() and not l.startswith("#"))
    return {int(i): int(a) for i, a in rows}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--terms", type=int, default=250000)
    parser.add_argument("--oeis", action="store_true")
    args = parser.parse_args()
    n = args.terms
    assert n >= 10000 and __debug__, "Use at least 10000 and do not pass -O"
    official = table() if args.oeis else None
    if official is not None:
        assert all(i in official for i in range(1, 10001))
    snapshot = sha256()
    segment = []
    largest_even_run = 0
    run = 0
    odd_fixed = []
    even_fixed = []
    for i, (x, y) in enumerate(islice(zip(by_rule(), by_blocks()), n), 1):
        assert x == y, (i, x, y)
        if i <= 10000:
            snapshot.update(f"{i} {x}\n".encode())
            if official is not None:
                assert x == official[i], (i, x, official[i])
        if 125 <= i <= 132:
            segment.append(x)
        assert position(x) == i, (x, position(x), i)
        assert fixed(i) == (i == x), (i, x)
        if i == x:
            (odd_fixed if i % 2 else even_fixed).append(i)
        run = run + 1 if x % 2 == 0 else 0
        largest_even_run = max(largest_even_run, run)
    assert odd_fixed == [1, 3]
    assert snapshot.hexdigest() == "0dcc8f031e4a98daf0e11f351e5b9516d0948aa0af1896cba531a828ec7d82ce"
    assert segment == [128,192,288,432,648,972,1458,2187]
    for j in range(1, 501):
        x = 4**j * (4**j + 1)
        assert position(x) == x and position(2*x) == 2*x
    print(f"{n} direct terms = block formula, all inverse and fixed point tests passed.")
    print("First 10000 terms agree with the OEIS A382822 snapshot.")
    print("Odd fixed points:", odd_fixed)
    print("First 15 even fixed points:", even_fixed[:15])
    print("Longest observed even run:", largest_even_run)
    print("Both infinite fixed point families checked through j=500.")


if __name__ == "__main__":
    main()
