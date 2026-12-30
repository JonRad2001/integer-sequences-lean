# Questions, prior work and contributions

Literature and repository checks were made on 29 and 30 December 2026. A successful Lean check establishes a proof of the formal statement. The correspondence with the source and the assessment of priority require separate arguments.

## A382822

Enrique Navarrete introduced [OEIS A382822](https://oeis.org/A382822) on 15 April 2025. See the [entry history](https://oeis.org/history?seq=A382822), [published data](https://oeis.org/A382822/b382822.txt) and [versioned record](https://github.com/oeis/oeisdata/blob/19c2adf31d931db6f3e4110521247c57fb09e0a1/seq/A382/A382822.seq).

The entry suggests a permutation, reports observations on runs of even terms and lists fixed points. We use positive even numbers, as in the data and programs. In [A382822.lean](A382822.lean), `Rule` starts at index zero. The public theorem `one_based_permutation` shifts to the OEIS convention and restricts both source and target to positive integers. Division by two occurs only on an even term. The fallback is unconditional once the half is known to have occurred. Existence and uniqueness prevent a vacuous conclusion.

The seven consecutive even terms at positions 125 through 131 are already visible in the published table. The statement proved here covers every positive run length, with an odd predecessor and successor. For fixed points the literal odd exceptions are 1 and 3. The [inverse formula](A382822Blocks.lean), the [exact link with A098482](A382822Domino.lean) and the [coverage criterion for general functions](GreedyDivision.lean) go beyond the short observations in the entry.

### Other greedy sequences

* Mateusz Kwaśnicki, solution to Clark Kimberling's problem 2548, [Crux Mathematicorum 30 (2004), 235–239](https://cms.math.ca/wp-content/uploads/crux-pdfs/CRUXv30n4.pdf#page=43). Compare [A050000](https://oeis.org/A050000). Kwaśnicki divides **any** current value by $q$, rounds down, and uses $p$ times the **current value** when the quotient is zero or used. The result involves multiplicative independence. Our rule resets on nonmultiples, divides exactly and applies $f$ to the **quotient** on a fallback. For $p=3,q=2$ the floor rule starts $1,3$ and the rule here starts $1,2$. With $b=4,d=2$ our sequence reaches every positive integer despite the common power. Thus even the coverage criteria need to be distinguished.
* J. C. Lagarias, E. M. Rains and N. J. A. Sloane, [The EKG sequence](https://arxiv.org/abs/math/0204011), Lemma 3. The use of repeated least-available choices to force coverage has a precedent in this different greedy permutation.

### Binary digit sums

* K. B. Stolarsky, [Integers whose multiples have anomalous digital frequencies](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/38/2/102666/integers-whose-multiples-have-anomalous-digital-frequencies), Acta Arithmetica 38 (1980), 117–128, Section 3, especially (3.10), (3.13), (3.20) and (3.23). For $p=3n$, the statistic $w(p)-w(\lfloor p/3\rfloor)$ is $w(3n)-w(n)$. The matrix up to transposition, recursion, binomial sums and leading Gaussian term for this statistic have precedents there.
* J. Schmid, [The joint distribution of the binary digits of integer multiples](https://matwbn.icm.edu.pl/ksiazki/aa/aa43/aa4347.pdf), Acta Arithmetica 43 (1984), 391–415, Theorem 1.2. The uniform estimate for the factors 3 and 1 already gives a route to the leading asymptotic after the fixed-point reduction. We make no priority claim for the digit distribution or the associated local estimate.
* [OEIS A098482](https://oeis.org/A098482) and its [table](https://oeis.org/A098482/b098482.txt). The proof identifies the balancing count with the unique formal series $P$ with constant coefficient 1 satisfying $((1-X)^2-4X^4)P^2=1$. The Lean statement works with this exact algebraic specification, independently of any finite table.

## A372983

Clark Kimberling introduced [OEIS A372983](https://oeis.org/A372983) on 9 July 2024. Charles R. Greathouse IV added the growth and record questions on 16 July 2024. See the [history](https://oeis.org/history?seq=A372983), [data](https://oeis.org/A372983/b372983.txt) and [versioned record](https://github.com/oeis/oeisdata/blob/19c2adf31d931db6f3e4110521247c57fb09e0a1/seq/A372/A372983.seq).

The recurrence begins at 4. Every numerator is a natural number and the denominator is a positive integer, so Lean natural-number division implements the requested floor. Index zero is excluded from all record comparisons. At index 3 the jump from 2 to 4 occurs. The question concerns $n>3$ and **every** $1\le k<n$. The theorem `no_record_skip` rules out the jump asked about. The theorem `record_step` identifies a preceding maximum when there is a new record. The integer lower bound is written $\lfloor\sqrt n\rfloor\le a(n)+2$ to avoid truncated subtraction.

The proof establishes the row pattern on square intervals by induction, including a finite base checked in the kernel. Numerical samples merely check that our definition and formula agree with the intended sequence.

Related entries include [A372982](https://oeis.org/A372982) and [A372984](https://oeis.org/A372984) with other initial data. [A372985](https://oeis.org/A372985) uses a second-order rule and has a related bound in a comment by Robert Israel. The [J. OEIS implementation of A372983](https://github.com/archmageirvine/joeis/blob/ca0a1305957e4ad5b71a9eb71cef8bd1068b5c4f/src/irvine/oeis/a372/A372983.java) computes terms of the sequence.

### Scope of the extension to other triples

The two questions above concern $(1,2,4)$ alone. We asked what survives under changes to those three numbers. The [classification and error laws](docs/InitialValues.md) and [growth theorem](A372983OrderMain.lean) are extensions developed in this project. They are not additional problems attributed to Greathouse. The starting triples for A372982 and A372984 give useful cross-checks because the recurrence is identical. None of the three entries requires the classification of an infinite set of triples.

* A. Cima, A. Gasull and V. Mañosa, [Dynamics of the third order Lyness' difference equation](https://arxiv.org/abs/math/0612407), §1.2. The autonomous real recurrence has a related invariant. [GeneralEnergy](A372983GeneralEnergy.lean) uses an increment estimate for a varying parameter with integer rounding. The floor and the index dependence are essential differences.
* The arbitrary-start theorem quantifies over functions taking values in the natural numbers, including zero, with the displayed recurrence at every index starting at four. The eight-tail result instead needs positive starting values and the stated inequalities. The proof gives a specific [outside example](A372983Extended.lean) showing why the number 551 cannot be used for every triple.
* The theorem for all starts in [Convergence](docs/Convergence.md) goes beyond the Lean proofs. Its evidence is the written argument, the finite computations in [tests/convergence](tests/convergence) and the [review](review/convergence/Report.de.md).
* B. Grammaticos, A. Ramani and R. Willox, [arXiv:2603.24871](https://arxiv.org/abs/2603.24871), study integrable nonautonomous forms of Lyness mappings. Rounding and growth do not occur there. It is listed as background.
* Searches for the extension included the three sequence identifiers, nonautonomous and rounded Lyness recurrences, the normalized error, growth order, and other initial conditions. We checked indexed sources up to 30 December 2026. The search did not cover zbMATH or MathSciNet. A search result for a program computing terms alone would not resolve the infinite statements.

## Search limits

The searches used the identifiers, nearby sequences, initial terms, recurrence fragments, names, and alternate descriptions such as greedy permutations, multiplying-dividing sequences, digit-sum differences, record increments and square-root bounds. They included OEIS and its history, GitHub code, repositories, commits, issues and pull requests, Left to Solve, Palomar, MathOverflow, arXiv, Zenodo and bibliographic search services. Searches on GitHub found incidental fragments of longer identifiers in Lean files. No earlier complete answer to the two exact sets of questions was identified in the sources checked.

Direct Google Scholar searches were blocked. Indexes have coverage and timing gaps. Unindexed work, unmerged branches, unpublished proofs and equivalent results with other terminology remain possible. This project claims no confirmed first solution and no endorsement by OEIS, Left to Solve or a journal.

## Contributions

* **Jonathan Radeck** initiated and funded the project and chose to run several AI systems in parallel. He changed the selection criterion from prize value to independently checkable progress on published questions. He required searches for earlier answers and counterexamples, independent criticism, complete Lean proofs and an explicit separation of proof checking from scientific priority. He approved public release and is the maintainer under [JonRad2001](https://github.com/JonRad2001).
* **OpenAI Codex (GPT-6.3 Astra)** coordinated the technical work, derived the greedy-sequence results, the original record and growth bounds, the initial eight-tail description, the unrestricted square-root bounds and the convergence proof for all starts, and wrote the corresponding proofs and tests. Codex also assembled the releases, reviewed sources and repeated the formal checks.
* **Claude Opus** agents independently checked the greedy rules and the fixed-point results, provided alternative arguments and identified related literature. In the extension Claude widened the starting class, gave a counterexample to an overbroad draft statement and developed the Lean proofs of the distribution laws and moments in the `A372983.Distribution` namespace. For the convergence theorem a Claude agent that had no part in the proof wrote the review and its programs. Claude then made the corrections and prepared version 1.2.
* **Gemini Neon** agents cross-checked the recurrence, record argument, arbitrary-start growth proof and sources. The mathematical cross-checks described here were carried out by AI systems.
* The original sequences and questions are credited to the contributors named above. The human project lead does not claim to have personally derived or verified each proof by hand. No independent human peer review is claimed.
