"""Independent arithmetic checks for the repeating-triple obstruction.

These are deliberately chosen local windows, not claimed to be reached
from the three initial terms in the OEIS entry. They exercise both
orientations of unequal small entries and the near-extremal constant case.
The general proof is in A372983OrderPlateau.lean and A372983OrderMain.lean.
"""
from itertools import product


def highs(D, H, p, ell, initial, length=64):
    ell = [ell[j % 3] for j in range(length+5)]
    high = [initial]
    rho = []
    for j in range(length+3):
        q = p+2*j+1+high[j]+ell[j+1]
        z = q//ell[j]+1
        high.append(z)
        rho.append(ell[j]*z-q)
        assert 1 <= rho[-1] <= ell[j]
        assert 9*H <= 10*z <= 11*H
    delta = [high[j+3]-high[j] for j in range(length+1)]
    for j in range(length):
        assert ell[j]*delta[j+1] == 6+delta[j]+rho[j+3]-rho[j]
        if j >= 14:
            assert 0 <= delta[j] <= 1
        if j == 0:
            continue
        assert ell[j+1]*(high[j+2]-high[j]) == (
            (ell[j+2]-ell[j+1])*high[j]+4+high[j+1]-high[j-1]
            +ell[j+2]-ell[j]+rho[j+1]-rho[j-1])
        back = p+2*j+4+ell[j+2]+high[j+2] < high[j+1]*ell[j]
        if back:
            assert rho[j] >= 4+ell[j+2]-ell[j+1]+high[j+2]-high[j]
        if j >= 14 and ell[j+2] > ell[j+1]:
            assert high[j+2]-high[j] > 8
            if back:
                assert rho[j] >= 8 and delta[j+1] == 0
                assert rho[j+3] <= rho[j]-6
    return high, rho


def equal_boundary(D):
    # All small terms D and all large terms H. The large-term equations
    # permit a long flat stretch. The adjacent division eventually fails.
    H = D**2
    p = (D-1)*H-1-2*D
    last = (D-4)//2
    for j in [0, 1, 2, D//4, last-1, last, last+1]:
        rho = D*H-(p+2*j+1+H+D)
        assert rho == D-2*j
        assert 1 <= rho <= D
        assert (p+2*j+4+D+H < H*D) == (j <= last)
    high, rho = highs(D, H, p, (D,D,D), H)
    assert high == [H]*len(high)
    assert rho == [D-2*j for j in range(len(rho))]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so all assertions are enabled.")
    count = 0
    for D in (2**30, 2**40+17, 10**30):
        equal_boundary(D)
        for power in (2, 4, 8, 12):
            H = D**power
            for offsets in product((-D//150, -1, 0, 1, D//150), repeat=3):
                low = tuple(D+a for a in offsets)
                for q in (95, 100, 105):
                    highs(D, H, D*H, low, H*q//100)
                    count += 1
    print(count, "prescribed triples and high-value recursions passed.")
    print("Three long constant windows reached their exact predicted boundary.")


if __name__ == "__main__":
    main()
