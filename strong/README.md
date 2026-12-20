# Strong and super-strong Rudin

[Preprint](preprint/strong-rudin.pdf) · [Source and build](preprint/README.md) · [Verification](verification/spectral.md) · [Partial Lean proof](../lean/StrongRudin/README.md)

The current draft gives one computer-assisted reduction to [OpenAI's spectral height inequality, Theorem 2.1 and Lemma 2.4](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf). It covers the maximum for every length $N\ge6$ and normalized uniqueness at the record lengths $N\ge8$. The step is unrestricted.

The new endpoint is $n_{K-1}\le t_K$. The inclusive search checks the two surviving lists at equality. The second search, the determinant and the spectral estimate all apply with this endpoint. The complete reproduction command is in the [computation record](verification/spectral.md).

## Earlier notes

<details>
<summary>Historical results, research notes and their original reproduction instructions</summary>

The material below records earlier stages of the project. The proof in the current preprint uses only the results it cites.

**Two computer-assisted results.** Both allow an arbitrary starting integer and use no conjectural height estimate.

- For every $N\ge6$ the maximum is exactly $Q_{24}(N)$ if the common difference is restricted to $0<|q|\le10^{3135}$. See [the weighted determinant](notes/weighted-signs.pdf), [the search with primitive lists](notes/primitive-window.md) and the [reproduction instructions](#reproduce-the-checks). Two computations with smaller tables reach [$10^{1816}$](notes/strong-reductions.pdf) and [$2^{7498}>10^{2257}$](notes/wide-window.md).
- For $6\le N\le1002$ the maximum is exactly $Q_{24}(N)$ for unrestricted common differences. See the [proof by comparing quartets](notes/profile-window.pdf) and [verifier](verification/profile_window.cpp).

**Conditional theorem for every length and every step.** [The proof](notes/falsifiable-abc.pdf) reduces strong Rudin to [van Frankenhuijsen’s Falsifiable abc, Conjecture 3.4](https://arxiv.org/pdf/2010.09493#page=10). Only multiquadratic fields of degree at most eight are needed. The conjecture gives a numerical error term that remains unproved. The argument uses neither IUT nor recent announcements. Pages 1–2 give the short implication using the step theorem. Pages 3–6 give a second proof using only the two rank-one computations.

[Theorem 2 of the earlier step proof](notes/strong-reductions.pdf) gives two sufficient numerical hypotheses for the unrestricted problem. Both remain unproved. [The working notes](WORKING.md) give the common notation, a minimal counterexample, an explicit failure of the three-pair argument and other open approaches.


## Exact equality for all sufficiently large lengths

**Stronger conclusion.** [The computation-free argument from Theorem B](notes/eventual-classification.md) classifies every sufficiently large maximizer. At each sufficiently large length where the benchmark gains a square, the maximizer is unique up to reversal and common square scaling, as in the super-strong conjecture. The cutoff is still not numerical. The earlier determinant-based proof of eventual equality is retained below.

**Consequence of OpenAI's moving binary forms theorem (13 December 2026).** Assuming Theorem B of [*The abc conjecture*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex) as stated, there is an $N_0$ such that the maximum is exactly $Q_{24}(N)$ for every $N\ge N_0$, with no restriction on the common difference. The cutoff is not explicit. This is a deduction from the preprint and the computer-assisted results cited below, not a Lean verification or a proof for every $N\ge6$.

**Proof.** In an arbitrary counterexample with $K$ square hits we have $N\le t_K<3K^2/8$, where $t_K$ is the zero-based index of the $K$-th benchmark hit. Sections 1–2 of the [primitive-list argument](notes/primitive-window.md) give a primitive progression $a+qn$ with $a,q>0$, preserving the $K$ hits at positions $0=n_0<n_1<\cdots<n_{K-1}<3K^2/8$. The same argument gives $\log q>6296+(23/2)(K-500)$ for $K\ge500$. It suffices to bound $K$ in this range.

Set $L=n_7$, $H=\log\max(a,q)$ and $F(X,Y)=\prod_{i=0}^7(X+n_iY)$. This is a primitive squarefree binary form of degree eight with coefficient height at most $7\log(1+L)$. At the primitive point $(a:q)$ each factor is a positive square at most $e^H(1+L)$. Thus the truncated prime count is $\log\operatorname{rad} F(a,q)\le4H+4\log(1+L)$. Theorem B with $d=1$, $r=8$ and $\eta=1/5$ therefore gives
$
\frac95 H \ \le\ C+(4+7C)\log(1+L),\qquad C=C_{1,8,1/5}.
$
The left side grows at least linearly in $K$ because $H\ge\log q$. The right side is $O_C(\log K)$ since $L<3K^2/8$. Hence $K$ is bounded, so the possible failing lengths $N$ are bounded too. The benchmark progression itself attains $Q_{24}(N)$.

## Where to resume on rank selection

The [Selmer moments draft](notes/selmer-moments.pdf) gives an upper bound on the average size of the 2-Selmer group for six positions under a bound on the number of congruent pairs. For $K$ positions in $[0,K^2]$, bounded multiplicity of each positive difference suffices. The draft has [finite checks](tests/check_selmer_moments.py) and still needs independent mathematical review.

The [binary test](notes/rank-selection.pdf) forces rational rank at least two on more than half of the sextuples in a least counterexample. To exclude it by rank selection, find **one** of those sextuples with 2-Selmer dimension at most five. Four dimensions come from rational 2-torsion, so the rank would then be at most one. A bounded average still allows dimension six on every qualifying sextuple. The remaining questions are how to force a small dimension on that specific family and how to handle configurations outside the congruent-pair bound.

## Main arguments

| Argument | Scope | Files |
|---|---|---|
| Affine copies of four positions | If a least counterexample contains $c$ copies of the same four-position pattern, including rescalings and reflections, its elliptic curve has rank at least $\min(c,8)$. For sufficiently large hit count $K$, all the copies give independent points and $c\le (12+o(1))\log K/\log\log K$. | [PDF](notes/affine-copies.pdf) · [TeX](notes/affine-copies.tex) · [Checks](tests/check_affine_copies.py) |
| Independence over signed roots | If $\log\max(a,q)>C K^2\log K$, every choice of four signed branches gives $2K-2$ independent points over multiquadratic fields. In the dense case under the assumptions from minimality this gives rational rank at least $K-4$ on a single twist for every interior core, for sufficiently large $K$. | [PDF](notes/independent-points.pdf) · [TeX](notes/independent-points.tex) · [Checks](tests/check_independent_points.py) |
| Elliptic curve ranks | A least counterexample gives rank at least 33 in total on a family of rational quadratic twists of one elliptic curve with full rational two-torsion. If the triangle products in the note have constant square class on the interior hits, this rank occurs on a single curve over the rationals. | [PDF](notes/rank-points.pdf) · [TeX](notes/rank-points.tex) · [Checks](tests/check_rank_points.py) |
| Few equal gaps | If every positive gap occurs at most three times in arbitrarily large configurations of $K$ hits in the relevant span, one curve over the rationals has rank at least $(3/4-o(1))K$. Together with the four-gap argument this gives eventual equality assuming ordinary rational abc and bounded ranks for curves with full rational two-torsion. | [PDF](notes/sparse-gaps.pdf) · [TeX](notes/sparse-gaps.tex) · [Checks](tests/check_sparse_gaps.py) |
| Three equal gaps | A least counterexample forces eight factors greater than $Q^{1/25}$ and a binary quartic identity with small coefficients, where $4Q$ is the normalized step. The two equations in eighth powers and all three mixed coefficients are simultaneous. | [PDF](notes/three-gaps.pdf) · [TeX](notes/three-gaps.tex) · [Checks](tests/check_three_gaps.py) |
| Rational abc | Assuming Baker's explicit abc conjecture over the rationals, four pairs with a common gap or three pairs with a common sum in a least counterexample require $\omega(Q)>(\log Q)/13$. The proof constructs eight equations in fourth powers. | [PDF](notes/rational-baker.pdf) · [TeX](notes/rational-baker.tex) · [Checks](tests/check_baker.py) |
| Falsifiable abc | A failure of strong Rudin would produce an algebraic triple with $h>d+r+\sqrt{41h}$ in the notation of van Frankenhuijsen, whose conjecture allows $4\sqrt h$. | [PDF](notes/falsifiable-abc.pdf) · [TeX](notes/falsifiable-abc.tex) · [Scalars](tests/check_window.py) |
| Effective Mordell | Six hits give a plane quartic of genus two. A coordinate bound of $1024(1+H)$ on the points of Section 5 would suffice, with $H$ the maximum logarithmic height of an individual coefficient. | [PDF, pp. 6–7](notes/quartic.pdf#page=6) · [TeX](notes/quartic.tex) · [Checks](tests/check_quartic.py) |
| Weighted sign columns | A counterexample at any step forces $h>s+1+10\sqrt h$ in degree at most eight, and $h_2>3s+31$ in degree at most 128, with $s$ the finite radical plus the normalized log discriminant. | [PDF](notes/weighted-signs.pdf) · [TeX](notes/weighted-signs.tex) · [Determinant checks](tests/check_factor.py) · [Branch checks](tests/check_roots.py) |
| Counting prime ideals | An estimate for how many prime factors the roots can share gives an alternative reduction to a proposed extension of Baker's explicit rational abc to certain number fields. This additional hypothesis remains unproved. | [Argument](notes/factor-count.md) · [Scalars](tests/check_factor.py) |
| Division polynomials at two | Comparing the constraints on $(1-a)/q$ from different quartets rules out a least counterexample with at most 52 hits. | [PDF](notes/profile-window.pdf) · [TeX](notes/profile-window.tex) · [Verifier](verification/profile_window.cpp) · [Tests](tests/check_length.cpp) |
| Elliptic curves and a determinant | A computer-assisted bound rules out counterexamples with absolute step at most $10^{1816}$. Either explicit bounded-degree abc or a numerical height bound on split genus-two curves as in Theorem 2 would settle every length. | [PDF](notes/strong-reductions.pdf) · [TeX](notes/strong-reductions.tex) · [Computation](notes/rank-window.md) · [Verifier](verification/rank_window.cpp) · [Scalars](tests/check_window.py) |
| Common difference and heights | For $K\ge22$ hits in the relevant span, the normalized step is $24$ or has at least $K-4$ distinct prime factors. Vojta on a fixed blowup gives eventual equality. The two numerical hypotheses in Section 4 remain open. | [PDF](notes/strong-rudin.pdf) · [TeX](notes/strong-rudin.tex) |
| Determinant | An unconditional lower bound on the step forces $\log\log q\gg\sqrt{K/\log K}$ in large counterexamples. The stated genus-two height estimate would give $K<10^{43}$, leaving a gap. | [PDF](notes/rudin-determinant.pdf) · [TeX](notes/rudin-determinant.tex) |
| Prime divisors | In large counterexamples the prime powers up to $(\log q)\exp((\log K)^{1+\eta})$, for fixed $0<\eta<1/4$, contribute a vanishing fraction of $\log q$. There is an analogous bound for all but one hit root. | [PDF](notes/prime-profile.pdf) · [TeX](notes/prime-profile.tex) · [Tests](tests/check_prime_profile.py) |
| Local signs | Both parities are necessary on every nonempty even subset of at most ten hits. For three distinct pairs with the same gap and $K\ge61$, all eight divisibility patterns occur. | [PDF](notes/rudin-parity.pdf) · [TeX](notes/rudin-parity.tex) |
| Selecting a Jacobian | For any $K\ge53$ hits with $8\mid q$ and $a$ odd, at least $11{,}747{,}542/22{,}957{,}480$ of all six-element subsets force rank at least two by a binary digit test. Finding one such subset with 2-Selmer dimension at most five would rule out the set. The note gives a direct certificate and compares this test with the quartet search. | [PDF](notes/rank-selection.pdf) · [TeX](notes/rank-selection.tex) · [Descent](verification/rank_selection.hpp) · [Checks](tests/check_selection.py) |
| Selmer moments | For a fixed number $s$ of distinct positions sampled from a set satisfying the congruent-pair bound in the draft, the 2-Selmer group sizes of the split Jacobians have uniformly bounded moments of order $0<\sigma<k/2$ for even $s\ge4$ and integers $k\ge1$ with $2^{k-1}\le s-2$. For sextuples this includes the first moment. | [PDF](notes/selmer-moments.pdf) · [TeX](notes/selmer-moments.tex) · [Checks](tests/check_selmer_moments.py) |
| Local Selmer image | With even counts in both parities, a progression with odd start and step divisible by eight forces a specified class in the local image at two when localization is injective. For steps congruent to eight modulo sixteen the image condition holds without injectivity. A genus-three example has rank exactly two but fails this test. | [PDF](notes/selmer-direction.pdf) · [TeX](notes/selmer-direction.tex) · [Certificate](tests/check_direction.py) |
| Compatible halves | The local conditions on the same pairwise classes for every quartet imply the corresponding 2-Selmer conditions on every larger even subset. Dimension and localization tests can still give new exclusions. | [PDF](notes/joint-descent.pdf) · [TeX](notes/joint-descent.tex) · [Study](experiments/selection/joint.py) |
| Two descents | If each gap occurs at most three times in arbitrarily large configurations of the relevant span, almost every quartet gives a point divisible by eight on its elliptic curve. The proof compares signs across overlapping quartets. The two new progressions depend on the quartet. | [PDF](notes/second-descent.pdf) · [TeX](notes/second-descent.tex) · [Checks](tests/check_second_descent.py) |
| Prime divisors and rank | For many hits, either few primes on each polynomial scale divide the step or nearly all primes on scales $K^\epsilon$ through $K^{1-\epsilon}$ do. In the first case almost every gap is accounted for by distinct primes up to $K$ outside the step, up to a factor $K^{o(1)}$. In the second, under the residue bound from minimality, almost every four-element subset yields a rational twist of rank at least $(3/4-o(1))K$. | [PDF](notes/prime-dichotomy.pdf) · [TeX](notes/prime-dichotomy.tex) · [Checks](tests/check_prime_dichotomy.py) |
| All cycles in the dense case | With the residue bounds from minimality and many prime divisors near $\sqrt K$, every prime up to $(1-\epsilon)K^2$ divides the step for large $K$. Every interior pair has $u_{ij}$ square, and every even interior subset of size at least four yields a point divisible by four in its Jacobian. | [PDF](notes/complete-cycles.pdf) · [TeX](notes/complete-cycles.tex) · [Checks](tests/check_complete_cycles.py) |
| Typical pairs in the sparse case | With few prime divisors near $\sqrt K$, almost every pair has a gap with at least $(\log K)^{2\log 2-1-o(1)}$ representations and a sum with at least $(\log K)^{\log 2-o(1)}$ representations. The argument works simultaneously for other linear forms. | [PDF](notes/typical-pairs.pdf) · [TeX](notes/typical-pairs.tex) · [Checks](tests/check_typical_pairs.py) |
| The two factors of a gap | In the sparse case both factors on almost every pair have squarefree part $K^{1+o(1)}$ and each usually determines the next vertex up to $K^{o(1)}$ choices. A trace estimate on long cycles shows that $q$ has only $K^{o(1)}$ different prime divisors up to $K^A$ for each fixed $A$. | [PDF](notes/balanced-factors.pdf) · [TeX](notes/balanced-factors.tex) · [Checks](tests/check_balanced_factors.py) |
| Shifted quadratic residues | For large $K$ in the sparse case of a least counterexample, at most $K^{1/2+o(1)}$ hits can lie in any one translate of the squares. At most $K^{4/7+o(1)}$ primes around $K$ can share a prescribed rational shift of small height. A Fourier calculation gives a complementary correlation that would need to be explained. | [PDF](notes/shifted-residues.pdf) · [TeX](notes/shifted-residues.tex) · [Checks](tests/check_shifted_residues.py) |
| Three independent classes | In the sparse case there are at least $K^2(\log K)^{2^s-s-1-o(1)}$ pairs of an $s$-element subset and a positive shift taking it into the hits, for each fixed even $s\ge4$, with three independent classes on its Jacobian. Every sufficiently large subset also contains many hits of the form $m\pm v^2$ giving three classes. Includes a certificate of rank exactly three. | [PDF](notes/three-classes.pdf) · [TeX](notes/three-classes.tex) · [Checks](tests/check_three_classes.py) |
| Two rational points and their division fields | In the case with few prime divisors near $\sqrt K$, almost every fixed even subset of at least four hits gives rank at least two and a point divisible by two exactly once. The joint 2-adic Galois image for the two specified points is maximal subject to rational two-torsion. | [PDF](notes/division-fields.pdf) · [TeX](notes/division-fields.tex) · [Checks](tests/check_division_fields.py) |
| Detecting division at small primes | Under a residue bound satisfied in any least counterexample, primes up to $\sqrt K$ detect the $2^h$-Selmer group on almost all subsets of each fixed even size. Here $h$ grows proportionally to $\log K$. In the few equal gaps case the corresponding point is divisible by $2^h$ and $\liminf\operatorname{ord}_2(q)/\log_2 K\ge 1/96$. | [PDF](notes/small-primes.pdf) · [TeX](notes/small-primes.tex) · [Checks](tests/check_small_primes.py) |
| 3-adic rank | A hypothetical counterexample forces positive ranks on many hyperelliptic Jacobians. Certain residue patterns force rank at least two. The missing direction is a rank upper bound. | [PDF](notes/rudin-local-rank.pdf) · [TeX](notes/rudin-local-rank.tex) |
| Five hits and abc | A direct rational triple gives an explicit defect bound. Combining it with the determinant gives eventual equality under the Robert–Stewart–Tenenbaum refinement. | [Derivation](notes/five-hits.md) · [Examples](tests/check_examples.py) |
| Five hits over number fields | Choosing one hit as a pivot gives an averaged defect estimate in degree at most eight. One fixed exponent of uniform number-field abc yields eventual equality. | [Proof](notes/pivot-abc.md) · [Local checks](tests/check_pivot.py) |

The determinant note treats the announced height inequality as a hypothesis. The earlier height note uses a different, weaker plane-model estimate. Neither conditional cutoff proves the statement for every $N$.

## Investigating van Frankenhuijsen’s conjecture

The [conditional proof](notes/falsifiable-abc.pdf) needs an inequality that remains open. These are separate partial results.

- [Successive fourth roots](notes/fourth-roots.pdf) shows that a counterexample to strong Rudin would force $h>2(d+r)+125$ in degree at most 128, with $r$ the finite radical. A second bound allows $13$ in place of $4$ in the conjecture. These constants use [primitive lists](notes/primitive-window.md). See the [proof source](notes/fourth-roots.tex) and [checks](tests/check_roots.py).
- [Totally real parameters](notes/real-parameters.pdf) narrows the needed case to fields of degree at most eight, with all conjugates of $j$ in $[1728,2^{48}]$ and with a large denominator. A failure of strong Rudin would violate the bound even with $\sqrt{47}$ in place of $4$. This uses the wider step computation.
- [Irreducible inverse images](notes/vf-descent.pdf) gives a descent in the field degree for rational maps permuting $0,1,\infty$ with an explicit coefficient bound. It includes all irreducible radical extractions. The last page explains a conditional use and a limitation of Alpöge’s announced inequalities.
- [Complex multiplication](notes/cm-vf.pdf) proves the inequality even after removing the finite radical for Legendre parameters with CM, assuming GRH for the corresponding imaginary quadratic character. There are also unconditional results for all conductors over almost all base fields, over all base fields through discriminant $2^{30}$, and for sufficiently large conductors over every field. See the [proof source](notes/cm-vf.tex) and [verifier](verification/cm.cpp).
- [The rational check](notes/rational-vf.md) verifies the inequality for every coprime $a+b=c$ with $a,b>0$ and $c\le2^{80}$. Its [verifier](verification/falsifiable.cpp) uses integer comparisons.

## Other approaches and evidence

- [Strong Rudin and the Collatz map](notes/collatz.pdf) rules out a direct transformation of five hit roots by short Collatz paths. The appendix constructs a different piecewise affine map whose universal convergence is equivalent to strong Rudin. No implication from the ordinary Collatz conjecture has been obtained.
- [Binary congruences](notes/quartet-digit.md) and [comparing rank-one quartets](notes/quartet-profile.md) use division polynomials at 2. The latter rules out the five positions $0,5,6,13,22$ for any nonzero step.
- [A separate conditional reduction](notes/conditional-rudin.pdf) assumes the precise log-volume inequality in Hypothesis 2. Its proposed justification uses a disputed IUT comparison. The other arguments on this page are independent of this hypothesis.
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
| `make -C strong check-cm THREADS=12` | Runs the scalar checks, direct enumeration controls under the undefined behavior sanitizer and full [CM computation](notes/cm-vf.pdf). Requires Python and GNU C++17 with OpenMP. |
| `make -C strong check-rational THREADS=16` | Runs the [rational search](notes/rational-vf.md) through $2^{80}$ with the arithmetic controls. Requires GNU C++17 with OpenMP and GMP. Use `check-rational-small` to run just the controls. |
| `make -C strong check-core` | Python 3.10+ standard library. Runs the [scalar verifier](notes/check_step.py), benchmark checks, the mixed-parity example, five-hit identities, pivot checks, scalar height comparisons, prime-divisor sign identities and the Selmer moment checks. |
| `make -C strong check-large THREADS=8` | Full computation for the $10^{1816}$ bound. Runs the scalar and early checks, then the rank-one and rank-two tests and the combinatorial search. Requires GNU C++17 with OpenMP, GMP C++ development files and Python. Allow 8 GB of available memory and several hours, depending on hardware. |
| `make -C strong check-wide THREADS=8` | Reproduces the [wider step bound](notes/wide-window.md) with the same dependencies. |
| `make -C strong check-length THREADS=8` | Verifies the [length bound through 1002](notes/profile-window.pdf) with arbitrary step. Same dependencies as the step computation. Allow 3 GB of RAM. Includes the checks below. |
| `make -C strong check-length-small` | Runs the profile checks and tests the search against direct enumeration, exact rational multiples and translated bit sets under the undefined behavior sanitizer. |
| `make -C strong check-profile` | Checks binary congruences on exact multiples and verifies the rank certificates of the five-position example. |
| `make -C strong check-selection-small THREADS=8` | Checks the certificate, the recursion and the six-position experiments through span 45, including benchmark controls. Requires Python, GNU C++17 with OpenMP and GMP C++ development files. |
| `make -C strong check-selection THREADS=8` | Adds a [comparison on longer prefixes](experiments/selection/study.cpp) in a temporary copy of the search. No change to the length verifier or its theorem. |
| `make -C strong check-joint THREADS=8` | Rebuilds the prefix sample and runs the [localization and joint tests](notes/joint-descent.pdf#page=6) on all 2,858 remaining eight-position sets. |
| `make -C strong check-conditional` | Checks only the arithmetic comparisons in the separate conditional draft. |
| `make -C strong check-early` | Only the short computation for 13 to 21 hits at 7500 bits. Use `check-factor-early` for the 16000-bit version. |
| `make -C strong check-verifier` | Cross-checks selected arithmetic and bit-set operations under the undefined behavior sanitizer. Includes known progressions, reduction of rational multiples, direct subset searches and direct enumeration of rank-two offsets. |
| `make -C strong check-window THREADS=8` | GNU C++17 with OpenMP, GMP C++ development files and Python. Runs the smaller standalone calculation using only rank one. Allow 2 GB of RAM and several minutes depending on thread count. |
| `make -C strong check` | Adds SymPy for the symbolic identities. Regenerates all five structural JSON certificates in a temporary directory, compares their contents and checks determinant identities. Tested with SymPy 1.14.0. |
| `make -C strong pdf` | TeX Live with latexmk, pdfLaTeX, Latin Modern and the packages in each preamble. Rebuilds the PDFs from source. |
| `make -C strong check-cpp` | A GNU C++17 compiler. Checks syntax of all eight historical programs without launching searches. |

Use Python with assertions enabled. These commands do not replay the external finite classification, verify a conjectural height inequality or certify the written proofs. The existing Lean workflow is separate.

</details>
