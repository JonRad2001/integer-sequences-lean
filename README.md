# Two integer sequences in Lean

[![Check Lean proofs](https://github.com/JonRad2001/integer-sequences-lean/actions/workflows/check.yml/badge.svg)](https://github.com/JonRad2001/integer-sequences-lean/actions/workflows/check.yml)

A greedy sequence has a step that can return a number without checking whether it appeared before. Why does it never repeat a value? A different recurrence starts by jumping from 2 to 4. Can a record ever skip another integer?

This repository gives machine-checked answers to questions in two entries of the On-Line Encyclopedia of Integer Sequences. One [further theorem](docs/Convergence.md) about arbitrary starting values rests on a written proof and is marked as such. The [sources and priority notes](SOURCES.md) distinguish the original questions, related results and the claims proved here. The Lean proofs are independent of the numerical tests.

## A382822. A permutation with arbitrarily long even runs

[Enrique Navarrete's sequence](https://oeis.org/A382822) starts at 1. After an odd term take the least unused positive even number. After $2t$, take $t$ if it is new and $3t$ otherwise. We index this sequence from 1.

* Every positive integer occurs exactly once. For **every** $L\ge 1$ there is a run of exactly $L$ even entries, starting with $2^L$ and bounded on both sides by odd entries. See [the Lean proof](A382822.lean) and [the argument in German](docs/A382822.de.md).
* There is an [explicit inverse](A382822Blocks.lean). The only odd fixed points are 1 and 3. For an even positive integer $e$, the [criterion](docs/Domino.de.md) is $3\nmid e$ and $\nu_2(e)+w(e)=2+w(\lfloor e/3\rfloor)$, where $w$ counts ones in base two.
* Let $F(X)$ count the positive indices $i\le X$ with $a(i)=i$. Let $B(m)$ count tilings of a strip of length $m$ with unit squares and two colours of dominoes, using equally many dominoes of each colour ([A098482](https://oeis.org/A098482)). Then for $N\ge 3$,

$$
2F(2^N-1)=5+B(N-1)+2B(N-2).
$$

The [counting proof](A382822Domino.lean) and the [formal power series identity](A382822Series.lean) give the exact formula. For **all real** $X\to\infty$ the [limit theorem](A382822Limit.lean) gives

$$
F(X)\sim\frac{X}{\sqrt{6\pi\log_2 X}}.
$$

The digit-sum literature already supplies the necessary distribution estimates. See [Stolarsky and Schmid](SOURCES.md#binary-digit-sums) and the [elementary derivation in German](docs/Density.de.md).

### A general coverage theorem

Replace 2 by an integer $b\ge 2$ and $3t$ by any positive integer-valued function $f(t)$ satisfying $f(bt)=bf(t)$ for positive $t$. From a nonmultiple of $b$ take the least unused positive multiple. Then **all positive integers occur** if and only if there are no positive $x,r,s$ with

$$
f^{\circ r}(x)=b^s x,\qquad s\ge r.
$$

For $f(t)=dt$ with a positive integer $d$, the sequence is a permutation exactly when $d>b$ and $d^r\ne b^s$ for every $r,s\ge 1$. For example, $(b,d)=(4,6)$ works even though the parameters share a factor, whereas $(4,8)$ fails because $8^2=4^3$.

[Proof in English](docs/GreedyDivision.md) · [Lean source](GreedyDivision.lean) · [Direct base-two proof](A382822Family.lean) · [Deutsche Erklärung für die Basis 2](docs/Multiplier.de.md)

## A372983. Records and a sharp square-root estimate

[Clark Kimberling's sequence](https://oeis.org/A372983) starts with $a(1)=1$, $a(2)=2$, $a(3)=4$. For $n\ge4$ use

$$
a(n)=\left\lfloor\frac{a(n-1)+a(n-2)+n}{a(n-3)+1}\right\rfloor .
$$

Charles R. Greathouse IV asked about its growth and its records in July 2024. For every $n\ge 1$,

$$
\lfloor\sqrt n\rfloor-2\le a(n)\le\lfloor\sqrt n\rfloor+4.
$$

The lower bound is attained at $(43+24k)^2$ and the upper bound at $(29+24k)^2-1$ for every integer $k\ge0$. Consequently $a(n)/\sqrt n\to1$. Every new record at $n>3$ exceeds the previous maximum by exactly one.

[Recurrence and row formula](A372983Core.lean) · [Induction on square intervals](A372983Rows.lean) · [Theorems](A372983Main.lean) · [Deutsche Herleitung](docs/A372983.de.md)

### Other starting values

The same rule can start at **any three nonnegative integers**. Every such sequence has [square-root order](A372983OrderMain.lean). For some $C\ge1$ depending on the starting values, $\sqrt n/C\le a(n)\le C\sqrt n$ for all sufficiently large $n$. This part is checked in Lean.

More is true. **For every start $a(n)/\sqrt n\to1$, and every such sequence ends in one of exactly eight tails.** The [proof guide](docs/Convergence.md) explains the argument. This theorem has a written proof with finite exact computations. It is not formalized in Lean. An [independent AI review](review/convergence/Report.de.md) with its own programs found no gap, and no human specialist has refereed it yet.

Lean also checks a version with a uniform starting index. Suppose the first three values $x,y,z$ are positive and $\min(x,z)\le 11y$ and $y\le 7xz$. From index 551 there are **exactly eight different possible tails**. There are still at least nine at index 550. The eight tails give just [four limiting error distributions](A372983Four.lean). For the original sequence the proportion of indices up to $N$ with $a(n)=\lfloor\sqrt n\rfloor$ tends to $25/96$.

[Guide to the Lean proofs, representative triples, sharp thresholds and distributions](docs/InitialValues.md) · [Uniform estimates](A372983Extended.lean) · [Distributional error bound](A372983CDF.lean) · [Moments](A372983Moments.lean)

## Reproduce the proofs

Use [elan](https://github.com/leanprover/elan), Git and Python 3.11 or newer. The Lean toolchain is 4.33.1. The dependency revisions are fixed by [lake-manifest.json](lake-manifest.json). From the repository root run

```sh
lake exe cache get
lake build
python3 -B tests/audit.py
python3 -B tests/replay.py
```

[IntegerSequences.lean](IntegerSequences.lean) imports the proofs in a common environment. The [audit](provenance/lean-audit.txt) queries [443 declarations](provenance/declarations.txt) for their dependencies. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. See the [local kernel replay](provenance/kernel-replay.txt) and the [public check workflow](.github/workflows/check.yml).

Optional independent numerical checks use the Python standard library. The default checks use fingerprints of published tables and require no network connection.

```sh
python3 -B tests/test382822.py --terms 2000000
python3 -B tests/count382822.py
python3 -B tests/test372983.py --terms 2000000
python3 -B tests/test_division.py
python3 -B tests/test372983Families.py
python3 -B tests/test372983Power.py
python3 -B tests/test372983SquareOrder.py
```

The finite computations behind the convergence theorem are [listed separately](docs/Convergence.md#run-the-finite-parts) and run in their own [workflow](.github/workflows/convergence.yml).

The [recorded results](provenance/numerical-tests.txt) include the first two million terms of each recurrence, 760 parameter pairs, exact counting checks up to $N=256$, all eight tail labels and 4,500 prescribed local windows.

## Credit and scope

Jonathan Radeck ([@JonRad2001](https://github.com/JonRad2001)) designed and funded this experiment in AI-assisted mathematics. He set the research priorities, required independent attempts to disprove proposed answers, and chose reproducible Lean verification as the publication standard. He maintains the public project. AI agents developed the proofs, wrote the Lean and Python code, checked the literature and reviewed the arguments. The [contribution statement](SOURCES.md#contributions) identifies the systems and roles. The formal checks establish the stated theorems. Neither scientific priority nor an external editorial decision follows from a successful build.

Source code and original exposition are distributed under [Apache 2.0](LICENSE). The linked publications and OEIS entries retain their own terms.
