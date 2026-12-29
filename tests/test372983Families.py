"""Independent arithmetic checks for the extended A372983 theorem.

No packages or network access required. Run
    python -B test372983Families.py
    python -B test372983Families.py --lean-data
The latter prints the numeric Lean tables. All certificates used by
the formal proofs are checked separately in the Lean kernel.
"""
from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path

P = ((1,2,0), (0,0,-1), (-1,-2,-1), (1,-1,0),
     (-1,-1,1), (-1,0,0), (-1,-1,-1), (1,0,2))
GC = (2,1,3,1,2,1,2,2)
T = (1,2,3,0,5,4,6,7)
W = ((1,1,1), (1,1,5), (1,1,2), (1,1,11),
     (1,5,5), (1,7,8), (1,2,8), (4,4,5))
BINS = range(-2,5)


def step(t, n):
    x,y,z = t
    return y, z, (y+z+n)//(x+1)


def go(t, i, j):
    for n in range(i,j):
        t = step(t,n)
    return t


def add(t, d):
    return tuple(x+d for x in t)


def states(i):
    st = add((*P[i],GC[i]),24)
    for m in range(24,30):
        S = [st]
        for j in range(2*m+1):
            t = step(st[:3],m*m+j)
            st = (*t,max(st[3],t[-1]))
            S.append(st)
        yield m,S


def phase(t):
    return P.index(add(go(t,4,576),-24))


def check_levels():
    # The larger box is the sole premise of enter_box.
    U = {t: 0 for t in product(range(7),range(18),range(32))}
    for n in range(9,576):
        if n in (24,100,196,324,570):
            # The saved lower bound can be forgotten here.
            U = {s: 0 for s in U}
        V = {}
        for s,p in U.items():
            t = step(s,n)
            V[t] = min(V.get(t,10**9), max(p,t[-1]))
        U = V
    assert len(U) == 8
    for i, t in enumerate(P):
        assert U[add(t,24)] >= GC[i]

    # The sharper box uses a8 <= a6+a7+8.
    U = {(c,d,e): 0 for c in range(7) for d in range(18) for e in range(c+d+9)}
    assert len(U) == 2583
    for n in range(9,576):
        if n == 17:
            U = {s: 0 for s in U}
        if n == 553:
            assert len(U) == 9
        if n == 554:
            assert len(U) == 8
        V = {}
        for s,p in U.items():
            t = step(s,n)
            w = t[-1]
            assert n < 41 or w <= p+1
            assert n < 175 or w+2 >= isqrt(n)
            assert n < 196 or w <= isqrt(n)+4
            V[t] = min(V.get(t,10**9), max(p,w))
        U = V

    for i,seed in enumerate(W):
        assert 1 <= seed[0] <= seed[1] <= seed[2] and phase(seed) == i
    for seed, n, expected, peak in [
            ((3,1,1),40,11,9), ((1,4,53),174,10,53), ((5,6,11),195,18,18)]:
        t = seed
        p = max(t)
        for k in range(4,n):
            t = step(t,k)
            p = max(p,t[-1])
        assert step(t,n)[-1] == expected and p == peak

    assert go((1,1,1),4,553) == (24,23,23)
    assert go((5,6,11),4,553) == (25,23,23)
    assert go((1,1,1),4,554) == go((5,6,11),4,554)
    print("Both checkpoint systems, eight witnesses and all three sharp thresholds pass.")


def check_tiles():
    for i in range(8):
        for m,S in states(i):
            assert S[6] == S[12] and S[m+6] == S[m+12]
            for t, (s,e) in enumerate(zip(S,S[1:])):
                w = e[-2]
                assert m-2 <= w <= m+4 and w <= s[-1]+1
                c = s[0]+w-2*m-1
                if t < 6:
                    assert -1 <= c <= 0
                elif t < 12:
                    assert c == 0
                elif t < m+6:
                    assert 0 <= c <= 1
                elif t < m+12:
                    assert c == 1
                else:
                    assert 1 <= c <= 2
        e = add(S[-1], -30)
        assert e[:3] == P[T[i]] and e[3] >= GC[T[i]]
    assert sorted(T) == list(range(8))
    assert all(T[T[T[T[i]]]] == i for i in range(8))
    print("All 48 rows, the two restored six-step loops and each phase transition pass.")


def bands(i):
    a,b = Counter(), Counter()
    for m,S in states(i):
        err = [s[-2]-m for s in S[1:]]
        a.update(err[6:12])
        b.update(err[m+6:m+12])
    return a,b


def proportions(i):
    A,B = Counter(), Counter()
    for _ in range(4):
        a,b = bands(i)
        A += a
        B += b
        i = T[i]
    return A,B


def variance(A,B):
    # The half intervals have width 1/2. Their conditional variance is 1/48.
    # Their centers, after subtracting the common mean 1/4, are k-1/2 and k-1.
    return (Fraction(1,48) + Fraction(sum(
        A[k]*(2*k-1)**2+B[k]*(2*k-2)**2 for k in BINS), 4*288))


def cdf(i, t):
    """Exact limiting CDF for a rational argument t."""
    t = Fraction(t)
    A,B = proportions(i)
    def clipped(x):
        return min(1,max(0,x))
    return sum(A[k]*clipped(2*(t-k)+1) + B[k]*clipped(2*(t-k)+2)
               for k in BINS) * Fraction(1,288)


def direct(seed,N):
    ans = Counter()
    t = seed
    for n in range(1,N+1):
        if n < 4:
            w = t[n-1]
        else:
            t = step(t,n)
            w = t[-1]
        ans[w-isqrt(n)] += 1
    return ans


def add_block(ans, values, copies, remaining):
    take = min(remaining,len(values)*copies)
    full,r = divmod(take,len(values))
    for k in values:
        ans[k] += full
    ans.update(values[:r])
    return remaining-take


def residual(ans, i, u, remaining):
    """Add at most one incomplete period without iterating long loops."""
    for j in range(4):
        d = 24*u+6*j
        for m,S in states(i):
            err = [s[-2]-m for s in S[1:]]
            blocks = [(err[:6],1), (err[6:12],1+d//6),
                      (err[12:m+6],1), (err[m+6:m+12],1+d//6),
                      (err[m+12:],1)]
            for values,copies in blocks:
                remaining = add_block(ans,values,copies,remaining)
                if not remaining:
                    return
        i = T[i]
    assert remaining == 0


def prefix(seed, N):
    """Exact integer-error histogram up to any N, inclusive."""
    if N < 576:
        return direct(seed,N)
    ans = direct(seed,575)
    i = phase(seed)
    A,B = proportions(i)
    q = A+B
    intercept = Counter()
    residual(intercept,i,0,48**2-24**2)
    u = isqrt(N)//24-1
    for k in BINS:
        ans[k] += u*intercept[k]+2*u*(u-1)*q[k]
    residual(ans,i,u,N+1-(24+24*u)**2)
    return +ans


def check_laws(N):
    for i,seed in enumerate(W):
        A,B = proportions(i)
        assert sum(A.values()) == sum(B.values()) == 144
        assert all(A[k] == A[1-k] and B[k] == B[2-k] for k in BINS)
        assert all(cdf(i,Fraction(t,4))+cdf(i,Fraction(2-t,4)) == 1
                   for t in range(-20,21))
        var = variance(A,B)
        assert var == ([Fraction(113,72)]*4+[Fraction(77,48)]*2+
                       [Fraction(197,144),Fraction(209,144)])[i]
        if i in (0,4,6,7):
            print("Phase",i,"A",vec(A),"B",vec(B),"Q",vec(A+B),"variance",var)
        for end in (575,576,577,2302,2303,2304,2305,5183,5184,8888,N):
            assert prefix(seed,end) == direct(seed,end)
    for seed in ((1,2,4),(1,2,3),(1,3,4),(3,1,1),(1,4,53),(5,6,11)):
        assert prefix(seed,N) == direct(seed,N)
    assert phase((1,2,4)) == phase((1,2,3)) == 1 and phase((1,3,4)) == 2
    huge = 10**80+987654321
    ans = prefix((1,2,4),huge)
    assert sum(ans.values()) == huge
    A,B = proportions(1)
    assert all(abs(ans[k]*288-huge*(A+B)[k]) <= 28000*isqrt(huge) for k in BINS)
    print("Exact prefix histograms agree with direct recursions up to",N)
    print("Exact counts for original seed at",huge,"in bins -2 through 4:")
    print(vec(ans))


def pack(t):
    return t[0] * 10000 + t[1] * 100 + t[2]

def compress(stages=(9, 24, 100, 196, 324, 570)):
    U = set(product(range(7), range(18), range(32)))
    for n in range(9, 571):
        if n in stages:
            yield (n, sorted(map(pack, U)))
        U = {step(t, n) for t in U}

def data():
    return ''.join((f'def S{n} : List ℕ := [\n  ' + ',\n  '.join((', '.join(map(str, S[a:a + 12])) for a in range(0, len(S), 12))) + ']\n\n' for n, S in compress() if n > 9))

def shortlevels():
    U = {go((c, d, e), 9, 17): 0 for c in range(7) for d in range(18) for e in range(c + d + 9)}
    for n in range(17, 577):
        if n in [17, 100, 196, 324, 576]:
            yield (n, sorted((1000000 * p + 10000 * x + 100 * y + z for (x, y, z), p in U.items())))
        H = {}
        for s, p in U.items():
            t = step(s, n)
            H[t] = min(H.get(t, 999), max(t[-1], p))
        U = H

def sharper():
    return ''.join((f'def B{n} : List ℕ := [\n  ' + ',\n  '.join((', '.join(map(str, S[a:a + 12])) for a in range(0, len(S), 12))) + ']\n\n' for n, S in shortlevels()))

def lean_state(s):
    return '⟨' + ','.join(map(str, s)) + '⟩'

def lean_data():
    rows = ['def tile (i : Fin 8) (r : ℕ) : Tile :=', '  match 7*i.val+r with']
    for i in range(8):
        for m, S in states(i):
            rows.append(f'  | {i * 7 + m - 24} => ⟨{lean_state(S[0])}, {lean_state(S[6])}, {lean_state(S[m + 6])}⟩')
        rows.append(f'  | {i * 7 + 6} => ⟨{lean_state(S[-1])}, zeroState, zeroState⟩')
    rows.append(f'  | _ => ⟨zeroState,zeroState,zeroState⟩')
    return '\n'.join(rows)

def vec(D):
    return '[' + ','.join((str(D[k]) for k in range(-2, 5))) + ']'

def table():
    print('def gainTable (i : Fin 8) : List ℕ :=')
    print('  match i.val with')
    for i in range(8):
        a, b = bands(i)
        print(f"  | {(i if i < 7 else '_')} => {vec(a + b)}")
    print()
    print('def law (i : Fin 8) : List ℕ :=')
    print('  match i.val with')
    for i, br in zip((0, 4, 6, 7), ('0 | 1 | 2 | 3', '4 | 5', '6', '_')):
        a, b = proportions(i)
        print(f'  | {br} => {vec(a + b)}')


def check_sources(show):
    from contextlib import redirect_stdout
    from io import StringIO
    out = StringIO()
    with redirect_stdout(out):
        table()
    sections = [
        ("Entry",data()), ("Short",sharper()), ("Tiles",lean_data()),
        ("Histogram",out.getvalue())]
    for suffix, data_text in sections:
        if show:
            print("A372983"+suffix+".lean")
            print(data_text)
        else:
            src = Path(__file__).resolve().parents[1] / ("A372983"+suffix+".lean")
            assert src.is_file(), src
            assert data_text.strip() in src.read_text(encoding="utf-8"), suffix


def main():
    parser = ArgumentParser()
    parser.add_argument("--lean-data", action="store_true")
    parser.add_argument("--terms", type=int, default=250000)
    opt = parser.parse_args()
    if not __debug__:
        raise RuntimeError("Run without -O so all assertions are enabled.")
    check_sources(opt.lean_data)
    if not opt.lean_data:
        check_levels()
        check_tiles()
        check_laws(opt.terms)


if __name__ == "__main__":
    main()
