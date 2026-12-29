"""Finite certificate for both questions in OEIS A372983.

Usage: python -B test372983.py --oeis
Without --oeis no network or data files are needed.
Use --lean-data to print the finite table used by the Lean proof.
"""
from argparse import ArgumentParser
from hashlib import sha256
from math import isqrt
from pathlib import Path
from urllib.request import urlopen


def direct(n):
    a = [0, 1, 2, 4]
    for i in range(4, n+1):
        a.append((a[-1]+a[-2]+i)//(a[-3]+1))
    return a


def official():
    path = Path(__file__).parent / "cache" / "A372983terms.txt"
    if path.exists():
        data = path.read_text(encoding="utf-8-sig")
    else:
        with urlopen("https://oeis.org/A372983/b372983.txt", timeout=30) as f:
            data = f.read().decode("utf-8-sig")
    return dict(tuple(map(int, row.split())) for row in data.splitlines()
                if row.strip() and not row.startswith("#"))


def state(a, m, t=0):
    i = m*m+t
    return (*a[i-3:i], max(a[:i]))


def step(s, n):
    x, y, z, peak = s
    w = (y+z+n)//(x+1)
    return y, z, w, max(w, peak)


def check_segment(a, m, lo, hi, p=None, q=None, cycle=False):
    first = state(a, m, lo)
    s = first
    for t in range(lo, hi):
        prev, s = s, step(s, m*m+t)
        w = s[2]
        assert w == a[m*m+t]
        assert m-2 <= w <= m+4 and w <= prev[3]+1
        if p is not None:
            c = prev[0]+w-2*m-1
            assert c <= p and q <= c+1, (m, t, p, q, c)
    assert s == state(a, m, hi)
    if cycle:
        assert s == first, (m, lo, hi, s, first)


def certificate(a):
    for m in range(2, 24):
        check_segment(a, m, 0, 2*m+1)
    for m in range(24, 48):
        check_segment(a, m, 0, 6, 0, 0)
        check_segment(a, m, 6, 12, 0, 1, True)
        check_segment(a, m, 12, m+6, 1, 1)
        check_segment(a, m, m+6, m+12, 1, 2, True)
        check_segment(a, m, m+12, 2*m+1, 2, 2)
    assert tuple(v + 24 for v in state(a, 24)) == state(a, 48)


def formula(a, n):
    """Compute any term using only the 2303 initial positive terms."""
    assert n >= 1
    m = isqrt(n)
    if m < 24:
        return a[n]
    b = 24+m % 24
    delta = m-b
    t = n-m*m
    if t < 6:
        j = t
    elif t < 12+delta:
        j = 6+(t-6) % 6
    elif t < m+6:
        j = t-delta
    elif t < m+12+delta:
        j = b+6+(t-m-6) % 6
    else:
        j = t-2*delta
    return delta + a[b*b+j]


def show_lean(a):
    for name, start, stop, t in [
            ("base", 2, 49, lambda m: 0),
            ("loopA", 24, 48, lambda m: 6),
            ("loopB", 24, 48, lambda m: m+6)]:
        print(f"private def {name} : ℕ → State")
        for m in range(start, stop):
            s = state(a, m, t(m))
            print(f"  | {m} => ⟨{', '.join(map(str,s))}⟩")
        print("  | _ => ⟨0, 0, 0, 0⟩\n")


def main():
    parser = ArgumentParser()
    parser.add_argument("--oeis", action="store_true")
    parser.add_argument("--terms", default=250000, type=int)
    parser.add_argument("--lean-data", action="store_true")
    opt = parser.parse_args()
    assert __debug__ and opt.terms >= 10000
    small = direct(48*48-1)
    certificate(small)
    if opt.lean_data:
        show_lean(small)
        return
    print("Finite certificate for all 46 rows from 2 through 47 verified.")
    print("48 cycles preserve the three previous terms and the running record.")
    a = direct(opt.terms)
    snap = "".join(f"{i} {a[i]}\n" for i in range(1,10001))
    assert sha256(snap.encode()).hexdigest() == "6f23c1bd09139e8735fed7a6fd7697d1e1c6efc0ef0f4134eadf5d9cdda0449c"
    print("First 10000 terms agree with the A372983 reference table fingerprint.")
    if opt.oeis:
        table = official()
        assert all(table[i] == a[i] for i in range(1,10001))
        print("All 10000 OEIS terms agree.")
    peak = 4
    first = {}
    for n in range(1, len(a)):
        assert a[n] == formula(small, n)
        diff = a[n]-isqrt(n)
        assert -2 <= diff <= 4
        first.setdefault(diff, (n, a[n]))
        if n >= 4:
            assert a[n] <= peak + 1
        peak = max(peak, a[n])
    assert -2 in first and 4 in first
    print("Direct recurrence and formula agree through index", opt.terms)
    print("First lower and upper equality (index, value):", first[-2], first[4])
    print("No record increase by more than one from n=4 onward.")
    for m in (24, 44, 99, 10**1200+9, 10**2400+2):
        for t in (0, 6, m, m+6, 2*m):
            n = m*m+t
            x, y, z, w = (formula(small, n-u) for u in (3, 2, 1, 0))
            assert w == (y+z+n)//(x+1)
    print("Additional large and boundary cases passed.")


if __name__ == "__main__":
    main()
