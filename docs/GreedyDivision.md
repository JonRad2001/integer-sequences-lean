# When does greedy division reach every positive integer?

Fix an integer $b\ge2$ and a function $f$ from the positive integers to themselves such that $f(bt)=bf(t)$. Start at $a_0=1$.

* After a nonmultiple of $b$, choose the least unused positive multiple of $b$. Call this a reset.
* After $bt$, append $t$ if it has never occurred. Otherwise append $f(t)$ unconditionally.

The rule determines a unique infinite sequence, since a finite prefix leaves infinitely many multiples available. For $b=2$ and $f(t)=3t$ this is [A382822](https://oeis.org/A382822) with the indices shifted by one.

## The coverage criterion

**Theorem.** Every positive integer occurs if and only if there are no integers $x\ge1$ and $s\ge r\ge1$ such that

$$
f^{\circ r}(x)=b^s x.
$$

Here $f^{\circ r}$ denotes iteration. No growth or injectivity assumption is needed.

**Proof of sufficiency.** Suppose there is no such relation. If $a_i,\ldots,a_{i+k-1}$ are multiples of $b$ then

$$
b^k a_{i+k}= f^{\circ e}(a_i),
$$

where $e$ counts the uses of the fallback rule in these $k$ steps. This follows by induction from $f(bt)=bf(t)$.

Suppose that from some index onward every term is a multiple of $b$. There are no repetitions in this tail. Indeed, a repetition over a distance $k>0$ would give the forbidden relation with $s=k$ and $1\le e\le k$. The case $e=0$ would give $b^k a_i=a_i$, also impossible.

A sequence of distinct positive integers eventually exceeds every fixed bound. In particular all sufficiently late terms exceed $b$ times every term preceding the tail. If such a term $a_j=bt$ uses the fallback, the earlier occurrence $a_i=t$ must be in the tail. Applying the displayed identity from $i$ to $j$ gives $f^{\circ e}(t)=b^{j-i+1}t$, again impossible. Thus every sufficiently late step divides by $b$. That would give an infinite descent in the positive integers.

There are therefore infinitely many resets. The chosen multiples increase strictly, so none can be missing forever. When $bt$ occurs, $t$ has already occurred or comes next. This proves coverage.

**Proof of necessity.** Suppose $f^{\circ r}(x)=b^s x$ with $s\ge r\ge1$ and suppose every positive integer occurs. Write $x_j=f^{\circ j}(x)$ and $M=\max_{0\le j<r}x_j$. Choose a prefix containing every positive integer through $b^r M$. Pick $k\ge r$ so large that $b^k x$ exceeds the maximum of that prefix. By coverage it occurs later.

From this occurrence onward all terms have a representation

$$
b^q x_j,\qquad 0\le j<r,\quad q+j\ge r.
$$

Indeed $q\ge1$. A fresh quotient $b^{q-1}x_j$ must exceed $b^r M$, so it still satisfies the inequality. A fallback produces $b^{q-1}x_{j+1}$. If $j+1=r$, this is $b^{q-1+s}x_0$, and $q-1+s\ge r$. This proves the invariant.

All subsequent terms are multiples of $b$. Only finitely many nonmultiples have appeared, which contradicts coverage. This completes the proof.

## When can a term repeat?

Suppose in addition that $f$ is injective on the positive integers and $f(t)>bt$ for all positive $t$. We prove by induction that every term is new and that every occurrence of $f(r)$ has an earlier occurrence of $br$.

The initial value 1 cannot be $f(r)$. A reset is new, and if it chooses $f(r)$ then the smaller multiple $br$ has already appeared. A fallback after $bt$ produces $f(t)$, whose required predecessor is the current term by injectivity. If $f(t)$ had appeared before, so would $bt$, contradicting the induction hypothesis.

A fresh quotient is new by definition. If it equals $f(r)$, the current term is $bf(r)=f(br)$. Hence $b^2r$ has appeared earlier. By the time the current term was reached, $br$ had appeared as well, since $b^2r$ forces $br$ by the next step.

Under these additional hypotheses, any relation $f^{\circ r}(x)=b^s x$ with positive exponents forces $s>r$. Thus the sequence is a permutation exactly when there is no relation with positive exponents.

## All integer multipliers

For $f(t)=dt$ with $d$ a positive integer, a relation is simply $d^r=b^s$. The coverage criterion and the preceding induction give the following classification.

| Parameters | All positive integers occur | No value repeats |
|---|---|---|
| $d<b$ | yes | no |
| $d=b$ | no | no |
| $d>b$, common positive power | no | yes |
| $d>b$, no common positive power | yes | yes |

To verify the remaining negative entries in the last column, if $d=b$ the sequence starts $1,b,b$. If $d<b$, it reaches $b^2$ by coverage. Steps other than resets never increase a term. The first term at least $b^2$ must therefore be a reset, by which point the smaller multiples $b$ and $bd$ have appeared. The step after $b^2$ repeats $bd$.

## Formal statement

The [Lean file](../GreedyDivision.lean) treats $f(0)$ as arbitrary. Conditions on $f$ are imposed only at positive inputs. See `GreedyDivision.exists_unique`, `coverage`, `injective`, `classification`, `multiplier_coverage`, `multiplier_injective` and `main`. See also the [comparison with Kwaśnicki's different division rule](../SOURCES.md#other-greedy-sequences).
