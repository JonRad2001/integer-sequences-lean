"""Large-state part of the proof for bounded solutions of OEIS A372983.

The six slots (A,c,B,a,C,b) are rotated so that the initial signed
difference A-a is G >= 220, the largest absolute difference.
A time is represented by (a,b), short for (a*G+b-G*G)/4 after the common
phase shift. G is fixed modulo 12. Every comparison is checked both at
the smallest admissible G and in the limit G -> infinity.
"""

from itertools import product


def order(u, v, g):
    eventual = u < v
    at_start = u[0]*g + u[1] < v[0]*g + v[1]
    if eventual != at_start:
        raise ArithmeticError(("comparison changes", u, v, g))
    return eventual


def energy(d, g):
    """Sum of the three squares, omitting the common term 3*G^2."""
    return 2*g*sum(d) + sum(x*x for x in d)


def test(s, residue, b, c, theta):
    g = 220 + (residue-220) % 12
    d = [0, -2*b, -2*c]
    q0, slope0 = energy(d, g), 2*sum(d)
    events = 0

    for stage in range(1, 21):
        z = (s + stage - 1) % 12
        finished = [0, 0, 0]
        latest = last = None

        def offset(j):
            k = 2*j % 3
            # Twice the offset from +G/2 or -G/2 for this slot.
            return z + finished[k] + (d[k] if j % 2 == 0 else -d[k])

        for _ in range(100):
            if all(finished):
                break
            # All signed differences stay positive, larger than 8, and
            # satisfy the strict triangle inequalities at every tested step.
            if min(d)+g <= 8 or max(d) >= min(d)*2+g:
                raise ArithmeticError(("outside triangle", g, d))
            candidates = []
            for j in range(6):
                i = 2*j % 3
                if finished[i]:
                    continue
                r = z*z - d[i]**2 - 2*(offset(j-1) + offset(j-2)) + 8
                four_time = r - 2*d[i]*g - g*g
                if four_time % 4:
                    raise ArithmeticError("nonintegral time")
                r += 4*((theta+j-four_time//4) % 6)
                u = (-2*d[i], r)
                if latest is not None:
                    next_slot = latest[0], latest[1] + 4*(1+(j-last-1) % 6)
                    if order(u, next_slot, g):
                        u = next_slot
                candidates.append((u, j))

            latest, last = min(candidates)
            for u, j in candidates:
                if j != last and not order(latest, u, g):
                    raise ArithmeticError("equal deadlines")
            i = 2*last % 3
            if last % 2:
                d[i] -= 2
            else:
                d[i] += 1
                finished[i] = 1
            events += 1
            if min(d)+g <= 0 or max(d)+g < 13:
                raise ArithmeticError(("residual bound not applicable", d, g))

            # Even the largest possible remaining gain of this stage
            # cannot bring the sum of squares back to its initial value.
            if (2*sum(d)+30 < slope0 and
                    energy(d, g)+30*(g+max(d)+6) < q0):
                return stage, events
        else:
            raise RuntimeError("event cap reached")
        if 2*sum(d) < slope0 and energy(d, g) < q0:
            return stage, events
    raise RuntimeError(("stage cap reached", s, residue, b, c, theta, d))


if __name__ == "__main__":
    count = longest = max_events = 0
    for s, residue, b, c, theta in product(range(12), range(12), range(6), range(6), range(6)):
        if (s-residue) % 2:
            continue
        length, events = test(s, residue, b, c, theta)
        count += 1
        longest = max(longest, length)
        max_events = max(max_events, events)
    print("checked starts", count, "max stages", longest, "max events", max_events)
