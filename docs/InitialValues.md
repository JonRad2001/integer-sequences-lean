# Changing the first three values of A372983

Fix a triple $x,y,z$ of nonnegative integers. Put $a_1=x$, $a_2=y$, $a_3=z$, and then

$$
a_n=\left\lfloor\frac{a_{n-1}+a_{n-2}+n}{a_{n-3}+1}\right\rfloor,\qquad n\ge4 .
$$

At which index can we forget the initial values? For a large class of triples, knowing one of eight labels suffices from index 551 on. The labels also determine the frequencies of all deviations from the integer square root. If the starting values are unrestricted, the order of growth still follows from the same recurrence.

## 1. Unrestricted starting values

For **each** nonnegative triple there is a constant $C\ge1$ such that for all sufficiently large $n$,

$$
\sqrt n/C\ \le a_n\le C\sqrt n.
$$

Both $C$ and the threshold can depend on the triple. An integer form gives a single $B\ge1$ such that $n\le B a_n^2$ and $a_n^2\le B n$ for every $n>B$. See [OrderMain](../A372983OrderMain.lean), theorems `square_integer` and `arbitrary_starts`. Initial zeros are allowed. The unused value at index zero does not enter the recurrence.

Here is a guide to the proof. Write $b_n=a_n+1$. The floor relation puts the products $b_i b_{i-3}$ in short intervals, which ties small values to large values three steps away. The necessary direction of the inequalities matters. In particular,

$$
i + b_{i-1}+b_{i-2}-2 < b_i b_{i-3}
\le i + b_{i-1}+b_{i-2}-2 + b_{i-3}.
$$

The [preliminary power bound](../A372983PowerDegree.lean) gives $i<T b_i^{12}$ for a fixed $T$. To improve the exponent, suppose $N$ is the first index at which $N>R b_N^2$, with $R$ chosen large enough. Set $D=b_N$, $H=\lfloor N/D\rfloor$. The preliminary bound forces $D$ to be large. The first-violation condition bounds all previous entries from below. The product inequalities then bound them from above.

[OrderRecord](../A372983OrderRecord.lean) packages the quantitative estimates on a backward interval ending at $N$. The [three-point](../A372983OrderTriple.lean), [two-point](../A372983OrderPair.lean) and [propagation](../A372983OrderSpread.lean) arguments force three low entries in positions of one parity modulo six. [OrderApproach](../A372983OrderApproach.lean) rules out this configuration using the bound on [long constant patterns](../A372983OrderPlateau.lean). This contradicts the choice of $N$. The quadratic lower bound on $b$ and the product inequality yield both sides of the estimate on $a$. The formal proof uses integer inequalities throughout this descent.

The estimate alone does not show that $a_n/\sqrt n$ converges to one. A separate [written proof](Convergence.md) shows this for every triple. It uses finite exact computations and is not formalized in Lean. The quantifiers cannot be exchanged even for positive triples. Given any proposed common starting index, [a triple of the form $(1,L,1)$](../A372983Criteria.lean) violates each of the two additive bounds below at some later index.

## 2. A class with eight tails

From here through the end of the note assume that the three entries are **positive** and satisfy

$$
\min(x,z)\le 11 y,\qquad y\le 7xz.
$$

This includes every positive nondecreasing or nonincreasing triple. It is a sufficient condition for the uniform thresholds below. Without it the same eight tails occur, by the [written proof for arbitrary starts](Convergence.md), but the index at which they begin has no common bound.

For all these triples the following thresholds are optimal simultaneously in the sense that each is the earliest index valid uniformly over the class.

| Beginning at | Assertion for all later indices, inclusive | Why the preceding index fails |
|---:|---|---|
| 41 | Any new record exceeds the previous record by one. | For $(3,1,1)$ the maximum 9 jumps to 11 at 40. |
| 175 | $a_n\ge\lfloor\sqrt n\rfloor-2$ | For $(1,4,53)$ the value at 174 is 10. |
| 196 | $a_n\le\lfloor\sqrt n\rfloor+4$ | For $(5,6,11)$ the value at 195 is 18. |
| 551 | There are exactly eight possible infinite tails. | At 550 at least nine tails occur, even in the smaller class below. |

The [upper guarantees](../A372983Extended.lean) are proved for `Weit`, the class displayed above. The witnesses to [sharpness](../A372983Criteria.lean) and [tail separation](../A372983Class.lean) already work in the subclass `Zul` with $\min(x,z)\le y\le xz$. These inclusions give optimality for the wider class. At $(1,991,1)$ the first three values from 551 are $22,26,24$, different from every one of the eight. This specific triple lies outside the class.

The following representatives number the tails from zero. Equality of tails means equality of **all** terms at the same indices from 551 on.

| Label | Representative | Next label after shifting the square root by six |
|---:|---|---:|
| 0 | $(1,1,1)$ | 1 |
| 1 | $(1,1,5)$ | 2 |
| 2 | $(1,1,2)$ | 3 |
| 3 | $(1,1,11)$ | 0 |
| 4 | $(1,5,5)$ | 5 |
| 5 | $(1,7,8)$ | 4 |
| 6 | $(1,2,8)$ | 6 |
| 7 | $(4,4,5)$ | 7 |

The third column concerns the normalized state just before $(24+6j)^2$. Subtract $24+6j$ from the three preceding terms to read the state at this boundary. It does not assert a period of six terms. [A372982](https://oeis.org/A372982) and [A372983](https://oeis.org/A372983) have label 1. [A372984](https://oeis.org/A372984) has label 2. See [`oeis_typen`](../A372983Counts.lean).

To reduce infinitely many starts to finite data, the [first five steps](../A372983Extended.lean) give $a_6\le6$ and $a_7\le17$. The next term satisfies $a_8\le a_6+a_7+8$. From here the last three entries determine the future. Tracking a lower bound for the largest value seen so far suffices to rule out skipped records. When paths merge we may keep the smaller lower bound. [Short](../A372983Short.lean) and [Sharp](../A372983Sharp.lean) check this finite stage. In [Tiles](../A372983Tiles.lean) the inductive step uses the repeating six-step portions within a square interval. The boundary transition permutes the eight states, so different labels stay distinguishable at arbitrarily late boundaries. [Tail](../A372983Tail.lean) locates the last merger.

## 3. Four error distributions

Let $H_n=a_n-\lfloor\sqrt n\rfloor$ and $E_n=a_n-\sqrt n$. The seven entries in each vector below correspond, in order, to $h=-2,-1,0,1,2,3,4$.

| Labels | $A_h$ | $B_h$ | Limiting variance of $E_n$ |
|---|---|---|---:|
| 0, 1, 2, 3 | 6, 23, 43, 43, 23, 6, 0 | 3, 16, 32, 42, 32, 16, 3 | $113/72$ |
| 4, 5 | 6, 26, 40, 40, 26, 6, 0 | 2, 18, 32, 40, 32, 18, 2 | $77/48$ |
| 6 | 4, 24, 44, 44, 24, 4, 0 | 0, 20, 24, 56, 24, 20, 0 | $197/144$ |
| 7 | 8, 20, 44, 44, 20, 8, 0 | 0, 16, 36, 40, 36, 16, 0 | $209/144$ |

The limiting frequency of $H_n=h$ is $(A_h+B_h)/288$. All other integers have frequency zero. In the original sequence the frequency of $a_n=\lfloor\sqrt n\rfloor$ is $(43+32)/288=25/96$.

For $E_n$ the [density](../A372983StepDensity.lean) is $A_h/144$ on $(h-1/2,h)$ and $B_h/144$ on $(h-1,h-1/2)$, zero elsewhere. The split comes from the two parts of the square interval. Their contributions are counted separately before taking the limit. The symmetry $g(t)=g(1/2-t)$ follows from the reflected rows of the [table](../A372983Table.lean). The empirical means of $H_n$ and $E_n$ converge respectively to $3/4$ and $1/4$. The [variance computation](../A372983Moments.lean) uses the empirical second moment minus the square of the empirical mean.

For every real threshold $t$ and every $N\ge1$ the [cumulative distribution estimate](../A372983CDF.lean) is

$$
\left|\frac{\#\{1\le n\le N:E_n\le t\}}{N} -
\int_{-\infty}^{t}g(v)\,dv\right|\le \frac{2300}{\sqrt N}.
$$

The constant is a uniform bound. No optimality claim is made for it. The [four-law theorem](../A372983Four.lean) distinguishes the four cumulative distribution functions and proves that all occur.

The [finite checks](../tests/test372983Families.py) regenerate the tile data, verify transitions, and compare the counting formulas with direct iteration. They serve as independent checks on the indexing. The proofs use the Lean kernel.
