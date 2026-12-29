"""Integer tests for the polynomial proof in A372983Power.md.

Run python -B test372983Power.py. No external files or packages needed.
Besides ordinary trajectories, deliberately chosen local windows exercise
the product comparisons at large indices. Those local windows do not
claim to arise from a trajectory starting at index one.
"""
from itertools import product
from math import isqrt


def q(b, i):
    return 1 + (b[i] - 1) // ((b[i - 1] + 1) * (b[i + 1] + 1))


def escape(C, Q, D):
    def R(S):
        return 4*(C*S+3)

    def H(S):
        return 12+S*R(S)

    def T3(S):
        return H(S)+6*S

    def T2(S):
        return H(S)+T3(R(S)**3)+6*S

    r = R(D)
    F = r+Q*(r+1)**2
    G = T2(2*r*r)+T3(r*r*F)
    J = H(D)+G
    return J+6*C*J+1


def trajectory(seed, stop):
    b = [1] + [v+1 for v in seed]
    for n in range(4, stop+1):
        b.append(1+(b[n-1]+b[n-2]+n-2)//b[n-3])
    L = 8*(3+sum(b[1:4])) + 1
    C = 36*(L+1)
    Q = max(q(b, 2), q(b, 3))
    T = escape(C, Q, 1)
    U = T*C**12
    for i in range(2, stop-2):
        assert q(b, i+2) <= q(b, i) <= Q
    for D in (1, 2, 3, 10, 78, 10**30):
        assert escape(C, Q, D) <= T*D**12
    for n in range(4, stop+1):
        v = b[n]**12
        assert n < T*v and v <= U*n**11


def local(x, first, seed, C):
    u = [None]*first + list(seed)
    while len(u) < 12:
        j = len(u)-3
        v = x+j+1+u[j+1]+u[j+2]
        u.append(v//u[j]+1)
        assert v < u[j]*u[j+3] <= v+u[j] <= C*x
    return u


def triple(x, seed, C):
    a,d,z,U,V,W,A,B,Z = local(x, 3, seed, C)[3:]
    S = max(A*A*B, A*A*Z)
    assert x > S*4*(C*S+3)
    assert a < A
    r = A-a
    assert S*a*U <= (S+1)*x
    assert d*V <= B*V+(r+1)*U
    assert z*W <= Z*W+(r+1)*U
    assert a*a*d <= A*A*B and a*a*z <= A*A*Z


def pair(x, seed, C):
    a,z,e,U,W,v,A,Z = local(x, 4, seed, C)[4:]
    S = A*(A+Z)
    assert x > S*4*(C*S+3) and v >= 4*(C*S+3)
    assert a < A
    assert a+z+e+5 <= W
    assert a*z <= A*Z+a+1
    assert a*(a+z) <= S


def single(x, seed, C):
    u = local(x, 0, seed, C)
    D = u[11]
    r = 4*(C*D+3)
    assert x > D*r
    assert all(u[j] >= r for j in (6, 7, 9, 10))
    assert u[5] <= D and u[6] < u[0]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so all assertions are enabled.")
    for seed in product(range(7), repeat=3):
        trajectory(seed, 512)
    for seed in [(1,2,4), (0,10**70,0), (10**100,1,10**200)]:
        trajectory(seed, 12000)
    print("346 trajectories, ceiling invariant and threshold checks passed.")
    C = 100
    for x in (10**60+71, 2**256+23):
        root = isqrt(x)
        for t in product(range(1,13), repeat=3):
            triple(x, t, C)
            a,d,z = t
            pair(x, (a,z,d*root), C)
            single(x, (a*root,d*root,x//z), C)
    print("3456 large windows per test type passed (triple, pair and single).")


if __name__ == "__main__":
    main()
