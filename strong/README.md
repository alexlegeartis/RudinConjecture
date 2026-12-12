# Strong Rudin

**Open research problem.** For a nonconstant progression of integers, count squares including zero. The target is

$$
\max_{a,q\in\mathbb Z,\ q\ne0}\#\{0\le n<N:a+qn\text{ is a square}\}
=Q_{24}(N)\qquad(N\ge6),
$$

where $Q_{24}(N)$ counts the squares in $1+24n$ on the same interval. Equality concerns the maximum count. Several progressions may attain it.

**Two computer-assisted results.** Both allow an arbitrary starting integer and use no conjectural height estimate.

- For every $N\ge6$ the maximum is exactly $Q_{24}(N)$ if the common difference is restricted to $0<|q|\le10^{3135}$. See [the weighted determinant](notes/weighted-signs.pdf), [the search with primitive lists](notes/primitive-window.md) and the [reproduction instructions](#reproduce-the-checks). Two computations with smaller tables reach [$10^{1816}$](notes/strong-reductions.pdf) and [$2^{7498}>10^{2257}$](notes/wide-window.md).
- For $6\le N\le1002$ the maximum is exactly $Q_{24}(N)$ for unrestricted common differences. See the [proof by comparing quartets](notes/profile-window.pdf) and [verifier](verification/profile_window.cpp).

**Conditional theorem for every length and every step.** [The proof](notes/falsifiable-abc.pdf) reduces strong Rudin to [van Frankenhuijsen’s Falsifiable abc, Conjecture 3.4](https://arxiv.org/pdf/2010.09493#page=10). Only multiquadratic fields of degree at most eight are needed. The conjecture gives a numerical error term that remains unproved. The argument uses neither IUT nor recent announcements. Pages 1–2 give the short implication using the step theorem. Pages 3–6 give a second proof using only the two rank-one computations.

[Theorem 2 of the earlier step proof](notes/strong-reductions.pdf) gives two sufficient numerical hypotheses for the unrestricted problem. Both remain unproved. [The working notes](WORKING.md) give the common notation, a minimal counterexample, an explicit failure of the three-pair argument and other open approaches.

The [preprint](../preprint/README.md) and [Lean proof](../lean/README.md) on the original conjecture establish an $O(\sqrt N)$ bound conditional on abc. That conclusion alone does not determine the maximum. The Strong Rudin material here consists of research drafts developed with AI assistance, with selected exact checks. It has no Lean verification.

## Main arguments

| Argument | Scope | Files |
|---|---|---|
| Falsifiable abc | A failure of strong Rudin would produce an algebraic triple with $h>d+r+\sqrt{41h}$ in the notation of van Frankenhuijsen, whose conjecture allows $4\sqrt h$. | [PDF](notes/falsifiable-abc.pdf) · [TeX](notes/falsifiable-abc.tex) · [Scalars](tests/check_window.py) |
| Effective Mordell | Six hits give a plane quartic of genus two. A coordinate bound of $1024(1+H)$ on the points of Section 5 would suffice, with $H$ the maximum logarithmic height of an individual coefficient. | [PDF, pp. 6–7](notes/quartic.pdf#page=6) · [TeX](notes/quartic.tex) · [Checks](tests/check_quartic.py) |
| Weighted sign columns | A counterexample at any step forces $h>s+1+10\sqrt h$ in degree at most eight, and $h_2>3s+31$ in degree at most 128, with $s$ the finite radical plus the normalized log discriminant. | [PDF](notes/weighted-signs.pdf) · [TeX](notes/weighted-signs.tex) · [Determinant checks](tests/check_factor.py) · [Branch checks](tests/check_roots.py) |
| Counting prime ideals | An estimate for how many prime factors the roots can share gives an alternative reduction to a proposed extension of Baker's explicit rational abc to certain number fields. This additional hypothesis remains unproved. | [Argument](notes/factor-count.md) · [Scalars](tests/check_factor.py) |
| Division polynomials at two | Comparing the constraints on $(1-a)/q$ from different quartets rules out a least counterexample with at most 52 hits. | [PDF](notes/profile-window.pdf) · [TeX](notes/profile-window.tex) · [Verifier](verification/profile_window.cpp) · [Tests](tests/check_length.cpp) |
| Elliptic curves and a determinant | A computer-assisted bound rules out counterexamples with absolute step at most $10^{1816}$. Either explicit bounded-degree abc or a numerical height bound on split genus-two curves as in Theorem 2 would settle every length. | [PDF](notes/strong-reductions.pdf) · [TeX](notes/strong-reductions.tex) · [Computation](notes/rank-window.md) · [Verifier](verification/rank_window.cpp) · [Scalars](tests/check_window.py) |
| Common difference and heights | For $K\ge22$ hits in the relevant span, the normalized step is $24$ or has at least $K-4$ distinct prime factors. Vojta on a fixed blowup gives eventual equality. The two numerical hypotheses in Section 4 remain open. | [PDF](notes/strong-rudin.pdf) · [TeX](notes/strong-rudin.tex) |
| Determinant | An unconditional lower bound on the step forces $\log\log q\gg\sqrt{K/\log K}$ in large counterexamples. The stated genus-two height estimate would give $K<10^{43}$, leaving a gap. | [PDF](notes/rudin-determinant.pdf) · [TeX](notes/rudin-determinant.tex) |
| Local signs | Both parities are necessary on every nonempty even subset of at most ten hits. For three distinct pairs with the same gap and $K\ge61$, all eight divisibility patterns occur. | [PDF](notes/rudin-parity.pdf) · [TeX](notes/rudin-parity.tex) |
| 3-adic rank | A hypothetical counterexample forces positive ranks on many hyperelliptic Jacobians. Certain residue patterns force rank at least two. The missing direction is a rank upper bound. | [PDF](notes/rudin-local-rank.pdf) · [TeX](notes/rudin-local-rank.tex) |
| Five hits and abc | A direct rational triple gives an explicit defect bound. Combining it with the determinant gives eventual equality under the Robert–Stewart–Tenenbaum refinement. | [Derivation](notes/five-hits.md) · [Examples](tests/check_examples.py) |
| Five hits over number fields | Choosing one hit as a pivot gives an averaged defect estimate in degree at most eight. One fixed exponent of uniform number-field abc yields eventual equality. | [Proof](notes/pivot-abc.md) · [Local checks](tests/check_pivot.py) |

The determinant note treats the announced height inequality as a hypothesis. The earlier height note uses a different, weaker plane-model estimate. Neither conditional cutoff proves the statement for every $N$.

## Investigating van Frankenhuijsen’s conjecture

The [conditional proof](notes/falsifiable-abc.pdf) needs an inequality that remains open. These are separate partial results.

- [Successive fourth roots](notes/fourth-roots.pdf) shows that a counterexample to strong Rudin would force $h>2(d+r)+125$ in degree at most 128, with $r$ the finite radical. A second bound allows $13$ in place of $4$ in the conjecture. These constants use [primitive lists](notes/primitive-window.md). See the [proof source](notes/fourth-roots.tex) and [checks](tests/check_roots.py).

## Other approaches and evidence

- [Binary congruences](notes/quartet-digit.md) and [comparing rank-one quartets](notes/quartet-profile.md) use division polynomials at 2. The latter rules out the five positions $0,5,6,13,22$ for any nonzero step.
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
| `make -C strong check-factor THREADS=28` | Reproduces the [$10^{3135}$ bound](notes/weighted-signs.pdf) including the short run for 13 to 21 hits and the weighted determinant. Requires Python and GNU C++17 with OpenMP and GMP C++ development files. Allow 8 GB of available memory and several hours, depending on hardware. |
| `make -C strong check-falsifiable THREADS=8` | Reproduces the second [conditional proof](notes/falsifiable-abc.pdf), including the scalar comparisons and both rank-one searches. Requires GNU C++17 with OpenMP, GMP C++ development files and Python. |
| `make -C strong check-core` | Python 3.10+ standard library. Runs the [scalar verifier](notes/check_step.py), benchmark checks, the mixed-parity example, five-hit identities, pivot checks, scalar height comparisons, fourth roots and quartic models. |
| `make -C strong check-large THREADS=8` | Full computation for the $10^{1816}$ bound. Runs the scalar and early checks, then the rank-one and rank-two tests and the combinatorial search. Requires GNU C++17 with OpenMP, GMP C++ development files and Python. Allow 8 GB of available memory and several hours, depending on hardware. |
| `make -C strong check-wide THREADS=8` | Reproduces the [wider step bound](notes/wide-window.md) with the same dependencies. |
| `make -C strong check-length THREADS=8` | Verifies the [length bound through 1002](notes/profile-window.pdf) with arbitrary step. Same dependencies as the step computation. Allow 3 GB of RAM. Includes the checks below. |
| `make -C strong check-length-small` | Runs the profile checks and tests the search against direct enumeration, exact rational multiples and translated bit sets under the undefined behavior sanitizer. |
| `make -C strong check-profile` | Checks binary congruences on exact multiples and verifies the rank certificates of the five-position example. |
| `make -C strong check-early` | Only the short computation for 13 to 21 hits at 7500 bits. Use `check-factor-early` for the 16000-bit version. |
| `make -C strong check-verifier` | Cross-checks selected arithmetic and bit-set operations under the undefined behavior sanitizer. Includes known progressions, reduction of rational multiples, direct subset searches and direct enumeration of rank-two offsets. |
| `make -C strong check-window THREADS=8` | GNU C++17 with OpenMP, GMP C++ development files and Python. Runs the smaller standalone calculation using only rank one. Allow 2 GB of RAM and several minutes depending on thread count. |
| `make -C strong check` | Adds SymPy for the symbolic identities. Regenerates all five structural JSON certificates in a temporary directory, compares their contents and checks determinant identities. Tested with SymPy 1.14.0. |
| `make -C strong pdf` | TeX Live with latexmk, pdfLaTeX, Latin Modern and the packages in each preamble. Rebuilds the PDFs from source. |
| `make -C strong check-cpp` | A GNU C++17 compiler. Checks syntax of all eight historical programs without launching searches. |

Use Python with assertions enabled. These commands do not replay the external finite classification, verify a conjectural height inequality or certify the written proofs. The existing Lean workflow is separate.
