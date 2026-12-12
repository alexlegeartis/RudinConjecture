# Strong Rudin

**Open research problem.** For a nonconstant progression of integers, count squares including zero. The target is

$$
\max_{a,q\in\mathbb Z,\ q\ne0}\#\{0\le n<N:a+qn\text{ is a square}\}
=Q_{24}(N)\qquad(N\ge6),
$$

where $Q_{24}(N)$ counts the squares in $1+24n$ on the same interval. Equality concerns the maximum count. Several progressions may attain it.

**Start with [the working notes](WORKING.md).** They give the common notation, a minimal counterexample, an explicit failure of the three-pair argument, and the remaining proof obligations. The research goal is a global argument for every length. Extending the numerical range is a separate project.

The [preprint](../preprint/README.md) and [Lean proof](../lean/README.md) on the original conjecture establish an $O(\sqrt N)$ bound conditional on abc. That conclusion alone does not determine the maximum. The Strong Rudin material here consists of research drafts developed with AI assistance, with selected exact checks. It has no Lean verification.

## Main arguments

| Argument | Scope | Files |
|---|---|---|
| Common difference and heights | For $K\ge22$ hits in the relevant span, the normalized step is $24$ or has at least $K-4$ distinct prime factors. Vojta on a fixed blowup gives eventual equality. The two numerical hypotheses in Section 4 remain open. | [PDF](notes/strong-rudin.pdf) · [TeX](notes/strong-rudin.tex) |
| Determinant | An unconditional lower bound on the step forces $\log\log q\gg\sqrt{K/\log K}$ in large counterexamples. The stated genus-two height estimate would give $K<10^{43}$, leaving a gap. | [PDF](notes/rudin-determinant.pdf) · [TeX](notes/rudin-determinant.tex) |
| Local signs | Both parities are necessary on every nonempty even subset of at most ten hits. For three distinct pairs with the same gap and $K\ge61$, all eight divisibility patterns occur. | [PDF](notes/rudin-parity.pdf) · [TeX](notes/rudin-parity.tex) |
| 3-adic rank | A hypothetical counterexample forces positive ranks on many hyperelliptic Jacobians. Certain residue patterns force rank at least two. The missing direction is a rank upper bound. | [PDF](notes/rudin-local-rank.pdf) · [TeX](notes/rudin-local-rank.tex) |
| Five hits and abc | A direct rational triple gives an explicit defect bound. Combining it with the determinant gives eventual equality under the Robert–Stewart–Tenenbaum refinement. | [Derivation](notes/five-hits.md) · [Examples](tests/check_examples.py) |

The determinant note treats the announced height inequality as a hypothesis. The earlier height note uses a different, weaker plane-model estimate. Neither conditional cutoff proves the statement for every $N$.

## Other approaches and evidence

- [Positive lattice reduction](structure/determinant/positive_lattice_reduction.md) and [optimizer](structure/crt/lattice_optimizer.py) describe the minimum index span of a prescribed root shape. The [four-root family](structure/crt/four_root_family.md) explains why root width alone loses essential information.
- [Polynomial obstruction](structure/crt/polynomial_obstruction.md), [cubic case](structure/crt/cubic_obstruction.md) and [Boolean gcd heights](structure/determinant/boolean_gcd_height.md) describe the limits of low-degree constructions.
- [Local lemmas](structure/LOCAL_LEMMAS.txt) and [mixed-parity determinants](structure/determinant/determinant_notes.txt) give elementary congruence and Vandermonde estimates.
- [Pattern obstructions](structure/rigidity/audited_pattern_lemmas.md) explain why forbidding a fixed finite catalogue of index patterns is insufficient.
- [November synthesis](structure/RESEARCH_UPDATE.txt) and [historical C++ searches](experiments/README.md) preserve earlier arguments and examples. Their historical ranges have been superseded.

## Finite input and related work

The small-case input is [Kravatskiy's verification through 157](https://github.com/alexlegeartis/OpenSmallProblems/blob/08aa2d2b35b571537ac4cc5c0de11cafa1f76899/results/number-theory/strong-rudin-finite-extension/solution.md), including the [157 endpoint check](https://github.com/alexlegeartis/OpenSmallProblems/blob/08aa2d2b35b571537ac4cc5c0de11cafa1f76899/results/number-theory/strong-rudin-finite-extension/verify/verify-157.py). It uses the small-pattern classifications of [González-Jiménez and Xarles](https://doi.org/10.1112/S1461157013000259). See the [companion project at the same revision](https://github.com/alexlegeartis/OpenSmallProblems/tree/08aa2d2b35b571537ac4cc5c0de11cafa1f76899/results/number-theory/strong-rudin-finite-extension) for the full verification, large-step estimate, four equal differences, and Kummer arguments. No higher numerical checkpoint is used here.

## Reproduce the checks

From the repository root, run any of the following targets.

| Command | Requirements and coverage |
|---|---|
| `make -C strong check-core` | Python 3.10+ standard library. Runs the [scalar verifier](notes/check_step.py), benchmark checks, the mixed-parity example and five-hit identities. |
| `make -C strong check` | Adds SymPy for the symbolic identities. Regenerates all five structural JSON certificates in a temporary directory, compares their contents and checks determinant identities. Tested with SymPy 1.14.0. |
| `make -C strong pdf` | TeX Live with latexmk, pdfLaTeX, Latin Modern and the packages in each preamble. Rebuilds the four PDFs from source. |
| `make -C strong check-cpp` | A GNU C++17 compiler. Checks syntax of all eight historical programs without launching searches. |

Use Python with assertions enabled. These commands do not replay the external finite classification, verify a conjectural height inequality or certify the written proofs. The existing Lean workflow is separate.
