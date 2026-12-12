# Strong Rudin

**Open research problem.** For a nonconstant progression of integers, count squares including zero. The target is

$$
\max_{a,q\in\mathbb Z,\ q\ne0}\#\{0\le n<N:a+qn\text{ is a square}\}
=Q_{24}(N)\qquad(N\ge6),
$$

where $Q_{24}(N)$ counts the squares in $1+24n$ on the same interval. Equality concerns the maximum count. Several progressions may attain it.

**Restricted theorem, computer-assisted.** For every $N\ge6$ the maximum is exactly $Q_{24}(N)$ if the common difference is restricted to $0<|q|\le10^{1816}$. The starting integer is arbitrary. See [Theorem 1 and its proof](notes/strong-reductions.pdf) and the [reproduction instructions](#reproduce-the-checks). This result uses no conjectural height estimate.

Theorem 2 gives two sufficient numerical hypotheses for the unrestricted problem. Both remain unproved. [The working notes](WORKING.md) give the common notation, a minimal counterexample, an explicit failure of the three-pair argument and other open approaches.

The [preprint](../preprint/README.md) and [Lean proof](../lean/README.md) on the original conjecture establish an $O(\sqrt N)$ bound conditional on abc. That conclusion alone does not determine the maximum. The Strong Rudin material here consists of research drafts developed with AI assistance, with selected exact checks. It has no Lean verification.

## Main arguments

| Argument | Scope | Files |
|---|---|---|
| Elliptic curves and a determinant | A computer-assisted bound rules out counterexamples with absolute step at most $10^{1816}$. Either explicit bounded-degree abc or a numerical height bound on split genus-two curves as in Theorem 2 would settle every length. | [PDF](notes/strong-reductions.pdf) · [TeX](notes/strong-reductions.tex) · [Computation](notes/rank-window.md) · [Verifier](verification/rank_window.cpp) · [Scalars](tests/check_window.py) |
| Common difference and heights | For $K\ge22$ hits in the relevant span, the normalized step is $24$ or has at least $K-4$ distinct prime factors. Vojta on a fixed blowup gives eventual equality. The two numerical hypotheses in Section 4 remain open. | [PDF](notes/strong-rudin.pdf) · [TeX](notes/strong-rudin.tex) |
| Determinant | An unconditional lower bound on the step forces $\log\log q\gg\sqrt{K/\log K}$ in large counterexamples. The stated genus-two height estimate would give $K<10^{43}$, leaving a gap. | [PDF](notes/rudin-determinant.pdf) · [TeX](notes/rudin-determinant.tex) |
| Local signs | Both parities are necessary on every nonempty even subset of at most ten hits. For three distinct pairs with the same gap and $K\ge61$, all eight divisibility patterns occur. | [PDF](notes/rudin-parity.pdf) · [TeX](notes/rudin-parity.tex) |
| 3-adic rank | A hypothetical counterexample forces positive ranks on many hyperelliptic Jacobians. Certain residue patterns force rank at least two. The missing direction is a rank upper bound. | [PDF](notes/rudin-local-rank.pdf) · [TeX](notes/rudin-local-rank.tex) |
| Five hits and abc | A direct rational triple gives an explicit defect bound. Combining it with the determinant gives eventual equality under the Robert–Stewart–Tenenbaum refinement. | [Derivation](notes/five-hits.md) · [Examples](tests/check_examples.py) |
| Five hits over number fields | Choosing one hit as a pivot gives an averaged defect estimate in degree at most eight. One fixed exponent of uniform number-field abc yields eventual equality. | [Proof](notes/pivot-abc.md) · [Local checks](tests/check_pivot.py) |

The determinant note treats the announced height inequality as a hypothesis. The earlier height note uses a different, weaker plane-model estimate. Neither conditional cutoff proves the statement for every $N$.

## Other approaches and evidence

- [Positive lattice reduction](structure/determinant/positive_lattice_reduction.md) and [optimizer](structure/crt/lattice_optimizer.py) describe the minimum index span of a prescribed root shape. The [four-root family](structure/crt/four_root_family.md) explains why root width alone loses essential information.
- [Polynomial obstruction](structure/crt/polynomial_obstruction.md), [cubic case](structure/crt/cubic_obstruction.md) and [Boolean gcd heights](structure/determinant/boolean_gcd_height.md) describe the limits of low-degree constructions.
- [Local lemmas](structure/LOCAL_LEMMAS.txt) and [mixed-parity determinants](structure/determinant/determinant_notes.txt) give elementary congruence and Vandermonde estimates.
- [Pattern obstructions](structure/rigidity/audited_pattern_lemmas.md) explain why forbidding a fixed finite catalogue of index patterns is insufficient.
- [November synthesis](structure/RESEARCH_UPDATE.txt) and [historical C++ searches](experiments/README.md) preserve earlier arguments and examples. Their historical ranges have been superseded.

## Finite input and related work

The new step bound and the all-length reductions use [González-Jiménez and Xarles, Theorem 1(S)](https://arxiv.org/abs/1301.5122) through length 52. This gives at least 13 hits in any counterexample.

Several earlier notes use [Kravatskiy's verification through 157](https://github.com/alexlegeartis/OpenSmallProblems/blob/08aa2d2b35b571537ac4cc5c0de11cafa1f76899/results/number-theory/strong-rudin-finite-extension/solution.md), including the [157 endpoint check](https://github.com/alexlegeartis/OpenSmallProblems/blob/08aa2d2b35b571537ac4cc5c0de11cafa1f76899/results/number-theory/strong-rudin-finite-extension/verify/verify-157.py). It uses the small-pattern classifications of [González-Jiménez and Xarles](https://doi.org/10.1112/S1461157013000259). See the [companion project at the same revision](https://github.com/alexlegeartis/OpenSmallProblems/tree/08aa2d2b35b571537ac4cc5c0de11cafa1f76899/results/number-theory/strong-rudin-finite-extension) for the full verification, large-step estimate, four equal differences, and Kummer arguments.

## Reproduce the checks

From the repository root, run any of the following targets.

| Command | Requirements and coverage |
|---|---|
| `make -C strong check-core` | Python 3.10+ standard library. Runs the [scalar verifier](notes/check_step.py), benchmark checks, the mixed-parity example, five-hit identities, pivot checks and scalar height comparisons. |
| `make -C strong check-large THREADS=8` | Full computation for the new step bound. Runs the scalar and early checks, then the rank-one and rank-two tests and the combinatorial search. Requires GNU C++17 with OpenMP, GMP C++ development files and Python. Allow 8 GB of available memory and several hours, depending on hardware. |
| `make -C strong check-early` | Only the short computation for 13 to 21 hits. |
| `make -C strong check-verifier` | Cross-checks selected arithmetic and bit-set operations under the undefined behavior sanitizer. Includes known progressions, reduction of rational multiples, direct subset searches and direct enumeration of rank-two offsets. |
| `make -C strong check-window THREADS=8` | GNU C++17 with OpenMP, GMP C++ development files and Python. Runs the smaller standalone calculation using only rank one. Allow 2 GB of RAM and several minutes depending on thread count. |
| `make -C strong check` | Adds SymPy for the symbolic identities. Regenerates all five structural JSON certificates in a temporary directory, compares their contents and checks determinant identities. Tested with SymPy 1.14.0. |
| `make -C strong pdf` | TeX Live with latexmk, pdfLaTeX, Latin Modern and the packages in each preamble. Rebuilds the five PDFs from source. |
| `make -C strong check-cpp` | A GNU C++17 compiler. Checks syntax of all eight historical programs without launching searches. |

Use Python with assertions enabled. These commands do not replay the external finite classification, verify a conjectural height inequality or certify the written proofs. The existing Lean workflow is separate.
