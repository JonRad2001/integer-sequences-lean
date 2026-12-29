"""Exact fixed-point counts for A382822. No third-party packages required.

Run python -B count382822.py beside test382822.py.
Use --oeis to check both binomial formulas against the A098482 table.
That option downloads the public table only when the local copy is absent.
The local theorem and its proof are in A382822Fixed.md.
"""
from argparse import ArgumentParser
from collections import Counter
from itertools import islice
from math import comb, pi, sqrt
from hashlib import sha256
from pathlib import Path
from urllib.request import urlopen
from test382822 import by_rule


def polynomials(n):
    """Coefficients of the first row of M(z)^L for 0 <= L <= n."""
    rows = [[Counter({0: 1}), Counter(), Counter()]]
    for _ in range(n):
        old = rows[-1]
        new = [Counter(), Counter(), Counter()]
        for i in range(3):
            for bit in (0, 1):
                out, j = divmod(2*i+bit, 3)
                for r, mass in old[i].items():
                    new[j][r+bit-out] += mass
        assert sum(sum(c.values()) for c in new) == 1 << len(rows)
        rows.append(new)
    return rows


def count_at_power(n, rows):
    """Number of fixed points in [1,2^n), via the shifted coefficients."""
    total = int(1 < 2**n) + int(3 < 2**n)
    for u in range(1, n):
        layer = rows[n-u-1]
        total += layer[0][1-u+u//2] + layer[2][2-u+(u+1)//2]
    return total


def balanced_dominoes(n):
    """OEIS A098482, counted directly by placement and color."""
    return sum(comb(n-2*k, 2*k) * comb(2*k, k) for k in range(n//4+1))


def verify_table():
    file = Path(__file__).parent / "cache" / "A098482terms.txt"
    if file.exists():
        s = file.read_text(encoding="utf-8-sig")
    else:
        with urlopen("https://oeis.org/A098482/b098482.txt", timeout=30) as f:
            s = f.read().decode("utf-8-sig")
    rows = dict(tuple(map(int, line.split())) for line in s.splitlines()
                if line.strip() and not line.startswith("#"))
    for n in range(201):
        alt = sum(comb(n-2*k, k) * comb(n-3*k, k) for k in range(n//4+1))
        assert balanced_dominoes(n) == rows[n] == alt
    print("Both binomial formulas agree with OEIS A098482 for n=0 through n=200.")


def exact_count(x):
    """Number in [1,x], by a separate digit DP on the original integer."""
    if x < 1:
        return 0
    # state = residue, D, length of the current zero suffix, equals upper prefix
    counts = Counter({(0, 0, 0, True): 1})
    for char in bin(x)[2:]:
        bound = int(char)
        new = Counter()
        for (res, diff, zeros, tight), mass in counts.items():
            for bit in range((bound if tight else 1)+1):
                out, j = divmod(2*res+bit, 3)
                state = (j, diff+bit-out, 0 if bit else zeros+1, tight and bit == bound)
                new[state] += mass
        counts = new
    assert sum(counts.values()) == x+1
    evens = sum(mass for (j, d, u, _), mass in counts.items()
                if j != 0 and u > 0 and d+u == 2)
    return evens + 1 + (x >= 3)


def main():
    assert __debug__, "Do not use -O"
    parser = ArgumentParser()
    parser.add_argument("--oeis", action="store_true")
    digest = sha256()
    for n in range(201):
        c = balanced_dominoes(n)
        assert c == sum(comb(n-2*k, k) * comb(n-3*k, k) for k in range(n//4+1))
        digest.update(f"{n} {c}\n".encode())
    assert digest.hexdigest() == "18f2b9c4ee5f5328cb5e30fa8d54aa1c6bbb20af7d38fe958e867aff9a7aafa8"
    print("Both binomial formulas agree with the 201-entry OEIS A098482 snapshot.")
    if parser.parse_args().oeis:
        verify_table()
    full = 250000
    rows = polynomials(256)
    targets = {1, 2, 3, 10, 70, 127, 128, 129, 999, 10000, 123456, full}
    direct = 0
    for i, x in enumerate(islice(by_rule(), full), 1):
        direct += int(i == x)
        if i in targets:
            assert exact_count(i) == direct
        if not (i & (i+1)):
            assert count_at_power(i.bit_length(), rows) == direct
    print("Fixed points up to", full, "by recurrence and digit DP:", direct)
    for n in range(3, 257):
        assert 2*count_at_power(n, rows) == (
            5 + balanced_dominoes(n-1) + 2*balanced_dominoes(n-2))
    print("A098482 identity verified for N=3 through N=256.")
    print("n | Fixed points below 2^n | Ratio to 2^n/sqrt(6*pi*n)")
    for n in (4, 8, 16, 32, 64, 128, 256):
        c = count_at_power(n, rows)
        if n <= 64:
            assert c == exact_count(2**n-1)
        print(n, c, f"{c * sqrt(6*pi*n) / 2**n:.9f}", sep=" | ")


if __name__ == "__main__":
    main()
