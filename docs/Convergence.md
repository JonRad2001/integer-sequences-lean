# Every start of A372983 ends in one of eight tails

Take any three nonnegative integers as $a_1,a_2,a_3$ and continue with

$$
a_n=\left\lfloor\frac{n+a_{n-1}+a_{n-2}}{1+a_{n-3}}\right\rfloor,\qquad n\ge4 .
$$

**Theorem.** Whatever the three starting values are, $a_n/\sqrt n\to1$. From some index on the sequence agrees term by term with exactly one of the eight sequences started at

$$
(1,1,1),\ (1,1,5),\ (1,1,2),\ (1,1,11),\ (1,5,5),\ (1,7,8),\ (1,2,8),\ (4,4,5).
$$

In particular $\lfloor\sqrt n\rfloor-2\le a_n\le\lfloor\sqrt n\rfloor+4$ for all large $n$, and the error $a_n-\sqrt n$ follows one of [four explicit distributions](InitialValues.md#3-four-error-distributions).

The index at which this begins depends on the start. [No common index exists](../A372983Criteria.lean), even for positive triples.

## What has been checked, and how

| Statement | Status |
|---|---|
| $\sqrt n/C\le a_n\le C\sqrt n$ for every start | [Lean](../A372983OrderMain.lean) |
| Eight tails from index 551 when $x,y,z>0$, $\min(x,z)\le11y$ and $y\le7xz$ | [Lean](../A372983Extended.lean) |
| $a_n/\sqrt n\to1$ for every start | Written proof with finite exact computations |
| Exactly eight tails for every start | Written proof with finite exact computations |

The last two rows are **not** formalized. A second AI system reviewed the written proof line by line, wrote its own programs for the finite parts and searched for counterexamples. It found no gap. It did find one false sentence about small indices in a supporting note, some outdated cross-references and four passages that needed more detail. The version here contains the corrections. The [report](../review/convergence/Report.de.md) and its [programs](../review/convergence) are included. No human specialist has refereed the proof so far, and we would welcome one.

The full text is in German.

| Part | Content |
|---|---|
| [Convergence](convergence/Convergence.de.md) | The main argument |
| [Checks](convergence/Checks.de.md) | Details on limit curves, rounding and the interval computation |
| [Basin](convergence/Basin.de.md) | One late window close enough to the diagonal forces convergence |
| [Rotation](convergence/Rotation.de.md) | Local event sequences near an alternating pattern |
| [Quarter](convergence/Quarter.de.md) | From convergence to an error of order $n^{1/4}$ |
| [Bounded](convergence/Bounded.de.md) | From there to a bounded error |
| [TailClassification](convergence/TailClassification.de.md) | From a bounded error to exactly eight tails |

## Outline of the proof

**Three pairs.** Put $b_n=a_n+1$. The recurrence gives $b_ib_{i+3}=i+O(\sqrt i)$ and $b_{i+6}-b_i=O(1)$. The last six terms therefore form three pairs, each with product close to $n$. Let $u_A,u_B,u_C$ be the differences inside the pairs, divided by $\sqrt n$ and taken with alternating orientation. Convergence of $a_n/\sqrt n$ to 1 means that all three tend to zero. By the Basin note it is enough that they come close to zero once, late enough.

**Between two contacts.** Call a moment a contact if two of the three differences agree. While they are strictly ordered, each pair moves in one direction only. Its speed is governed by a small integer problem. For a pair with normalized entries $X$ and $Y=1/X$ and driving difference $\beta$, one looks at integers $P\ge1$, $Q\ge0$ with $0<PY-QX\le X-\beta$. This is where the floor function enters. In four numerical runs without the floor the quotients were still oscillating strongly at $n=10^6$.

**A quantity that drops.** At a contact write $a$ for the two equal values and $b$ for the third, with signs chosen so that $a\ge b$. Then

$$
F(a,b)=2a^2+b^2-\tfrac{7}{10}\max(a,0)\min\bigl(\max(a,0),\max(-b,0)\bigr)
$$

is strictly smaller at the next contact. Direct estimates cover the cases where the three differences have the same sign or almost do. For the rest an integer interval computation encloses all possible transitions, not only those seen in examples. It starts from 640 rectangles and closes every one of them after at most seven subdivisions.

**Many tiny steps.** Near a point where all three differences agree, the drop in $F$ could become arbitrarily small. A second comparison function handles this region. It cannot increase, by the finite case analysis in the Rotation note. If the quotients did not converge, one would take late contacts at which $F$ approaches its upper limit and trace them back, which contradicts one of the two statements.

**From convergence to eight tails.** Convergence first improves to $a_n=\sqrt n+O(n^{1/4})$ and then to $a_n=\sqrt n+O(1)$. After that only finitely many relative positions of the six entries remain possible over the long run. A symbolic argument with 15,552 cases removes the large ones. An exhaustive run over the remaining 22,188,041 states ends in the eight known states every time.

## Run the finite parts

Python 3 and a C99 compiler are enough. There are no input files.

```sh
cd tests/convergence
cc -std=c99 -O3 -fno-math-errno test372983Crossings.c -o crossings && ./crossings
cc -std=c99 -O3 test372983Tails.c -o tails && ./tails
python3 -B test372983Rotation.py
python3 -B test372983Quarter.py
python3 -B test372983LargeTails.py
```

On our desktop computer the first took one minute and the second three. The programs exit with an error if any case stays open. The [public workflow](../.github/workflows/convergence.yml) runs them on every change.

The review also iterated all 27,270,901 starts with entries from 0 to 300. Each one had joined one of the eight tails before index 576. This is a test of the statement and plays no part in the proof.

## Relation to the OEIS question

The [entry A372983](https://oeis.org/A372983) asks about growth and records for the start $(1,2,4)$. That question has its own [complete Lean proof](../A372983Main.lean). The statement about all starts is an extension made in this project. We know of no earlier proof of it. See [sources and search limits](../SOURCES.md#a372983).
