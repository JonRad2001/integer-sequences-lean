"""Independent finite tests for GreedyDivision.lean. Run without -O.
They test the implementation and boundary cases, never infinite coverage.
"""
from itertools import islice


def sequence(b, f):
    x, j = 1, b
    seen = set()
    while True:
        yield x
        seen.add(x)
        if x % b:
            while j in seen:
                j += b
            x = j
        else:
            t = x // b
            x = f(t) if t in seen else t


def literal(b, f, n):
    a = [1]
    while len(a) < n:
        x = a[-1]
        if x % b:
            a.append(next(y for y in range(b, b*(len(a)+2), b) if y not in a))
        else:
            t = x//b
            a.append(t if t not in a else f(t))
    return a


def main():
    assert __debug__
    for b in range(2, 21):
        for d in range(1, 41):
            f = lambda t: d*t
            a = list(islice(sequence(b, f), 2000))
            assert a[:80] == literal(b, f, 80)
            assert all(x > 0 for x in a)
            assert (len(set(a)) == len(a)) == (d > b)
            if d < b:
                assert set(range(1, 24)) <= set(a)
            if d == b:
                assert a == [1] + [b]*1999
            if d == b*b:
                assert a == [b**i for i in range(len(a))]
    # A nontrivial common power, 8^2 = 4^3. An early nonmultiple
    # does occur, so testing only for pure powers of the base would fail.
    assert list(islice(sequence(4,lambda t: 8*t),9)) == [1,4,8,2,12,3,16,32,64]
    # Nonlinear maps F satisfying F(2t) = 2F(t).
    def increasing(t):
        k = t & -t
        return k*(2*(t//k) + 1)
    def fixed_ray(t):
        return 4*t if t & (t-1) == 0 else increasing(t)
    for f in (increasing, fixed_ray):
        assert all(f(2*t)==2*f(t) and f(t)>2*t for t in range(1,2001))
        assert len({f(t) for t in range(1,2001)}) == 2000
    a = list(islice(sequence(2, increasing),10000))
    assert len(set(a)) == len(a) and set(range(1, 101)) <= set(a)
    assert list(islice(sequence(2, fixed_ray),100)) == [2**i for i in range(100)]
    print("760 multiplier pairs, an incommensurate-growth example and a return on one ray passed.")


if __name__ == "__main__":
    main()
