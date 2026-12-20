# Strong and super-strong Rudin in Lean 4

[Preprint](../../preprint/strong-rudin/strong-rudin.pdf) · [Proof crosswalk](CROSSWALK.md) · [Computation record](../../research/verification/spectral.md)

[`strong_and_super_of_fixed_pivot`](Main.lean) proves `Claim ∧ SuperClaim` from [three inputs](#remaining-inputs). There is no separate hypothesis for lengths up to 52. [`SmallCertificate.records`](PivotAverages.lean) derives all eight threshold classifications using the same small table and local estimates.

**The last hit is the pivot.** [`FixedPivot.weighted_mean_eq` and `value_le`](FixedPivot.lean) identify and bound the archimedean mean. [`FixedPivot.gap`](PivotAverages.lean) averages all $K-4$ windows, starting at the first hit. It gives $3\log q<32\max(K,249)$ from the [three open local inequalities](CROSSWALK.md#the-three-open-local-inequalities). For the shorter records, a single five-hit window gives $q\le2^{3600}$.

**The determinant argument in §§4–5 is complete in Lean.** [`threeColumnBound_verified` and `determinant_verified`](ThreeColumn.lean) have no extra hypotheses. For $K\ge249$, [`Short.large_step_lower`](Main.lean) proves the opposite bound $32K\le3\log q$ for a `Short` progression.

## Replay

From the repository root, with elan and Python 3 installed, run

```sh
bash lean/tools/fetch-cache.sh
bash lean/tools/verify-strong.sh
```

Run `bash checks/replay_small.sh` from the root with a C++ compiler, GMP and OpenMP. The [exporter](../../checks/export_small.cpp) supplies untrusted rows. The [generator](../../checks/small.py) writes Lean integer literals. The kernel checks the four record masks and the nine-hit walk, splitting the latter into 12 branches by the first positive offset. The generated theorem `Search.joint_certificate` still needs the two arithmetic statements for these rows.

The [script](../tools/verify-strong.sh) checks the source, builds with warnings treated as errors, prints the joint theorem's type and audits [276 declarations](../tools/StrongAudit.lean). The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. An axiom audit does not discharge hypotheses in a theorem's type.

## Records, rank and the minor

- [EightRecords](EightRecords.lean) proves `eightRecords_iff` and `strong_and_super_of_records`. The eight lengths are 8, 13, 16, 23, 27, 36, 41 and 52. The threshold statements imply both small-length results by extension and normalization. The reverse implication uses maximality and uniqueness at the records. [RecordBlocks](RecordBlocks.lean) proves that a first failure would be primitive, would have step divisible by eight and different from 24, and would contain no shorter record block. Its first nine hits, if present, satisfy the nine-hit prefix bounds.
- [FlagBalance](FlagBalance.lean) proves `heavy_flag`, `rational_mark_balance` and `rational_mark_zero`. The contact and height estimates are explicit hypotheses.
- [TraceRank](TraceRank.lean) proves `rank_from_trace`, including the three bounds on the dimension deficit. [ProjectionRank](ProjectionRank.lean) proves the Frobenius estimate by Cauchy–Schwarz. [SpanningRank](SpanningRank.lean) constructs a symmetric projection by adjoining one vector at a time and proves `rank_from_spanning`. [OddSignRank](OddSignRank.lean) centers the pair bounds and proves `odd_sign_rank`. Its hypotheses include the centered entry bounds, the prime weight bound, the generator count and the column decompositions. [RootSigns](RootSigns.lean) and [SignGram](SignGram.lean) supply the signed congruences and centered bounds for actual square hits. [PrimeWeight](PrimeWeight.lean) and [SignDimension](SignDimension.lean) give the required rank under $K\le8\omega(q/4)$.
- [MinorColumns](MinorColumns.lean) and [NonzeroMinor](NonzeroMinor.lean) construct the nonzero integral minor of order $K-5$. [MinorLower](MinorLower.lean) proves its divisibility bound. [MinorUpper](MinorUpper.lean) proves the required root bound and Hadamard estimate. [`minorEstimates_verified`](MinorEstimates.lean) combines them.
- [ThreeColumn](ThreeColumn.lean) bounds the span of the last $8s-7$ roots of an actual shortest counterexample, where $s=\omega(q/4)$. If $K>8(s-1)$, at least $s$ of these roots agree in the three heaviest sign columns. The weighted Gram estimate contradicts the span bound. This proves $K\le8(s-1)$ and supplies the weaker `ThreeColumnBound` required by [`determinant_from_threeColumnBound`](MinorEstimates.lean).

## The reduction

- [Benchmark](Benchmark.lean) and [Positions](Positions.lean) characterize the indices of squares in $1+24n$. The paper's $t_{j+1}$ is `idx j`. A record is exactly a length $N\ge8$ of the form `idx j + 1`. The proof bounds the inclusive span by $t_K$ and rules out a shifted progression with step 24.
- [Minimum](Minimum.lean) reduces a failure of either claim to a common least counterexample `Short`. Both endpoints are squares and the progression is primitive. [Parity](Parity.lean) proves that $8\mid q$.
- [Window](Window.lean) uses `prefix_window` in both ranges. The number of misses before hit $j$ is $n_j-j\le N-K$. Maximizing $n_j-sj$ selects a prefix with offsets $m_i\le si$. [Reduction](Reduction.lean) counts the translated hits and passes both possible origins of each quartet to the arithmetic test.
- [Checker](Checker.lean) uses a natural number as a set of positions. Bit $d$ of row $(b,c)$ allows the quartet $0,b,c,d$. [Search](Search.lean) proves that changing the origin, scaling and reversing preserve the normalized key. It proves that clearing a bit preserves every other choice and that intersecting translated rows retains every genuine continuation. `choices_ok` bounds the next position by reserving the later hits from right to left. These facts give `check_sound`.
- [Local](Local.lean) checks the pivot, Plücker and fourth-root identities and the deduction of `five_hit` and `average_five` from local and averaged inequalities. [Gap](Gap.lean) proves $3\log q<32\max(K,249)$ from `Upper` and derives the $2^{4000}$ cutoff.
- [Primes](Primes.lean) proves the prime product bound for the determinant by comparing arbitrary sets of distinct odd primes with a finite sieve checked by the kernel. [Determinant](Determinant.lean) shows that the proposed bounds for a minor are incompatible for **all** $K\ge249$.
- [SignLift](SignLift.lean) separately proves the integral sign congruence by factoring the odd polynomial. Section 5 constructs the same polynomial, up to a factor of eight, by splitting the eleventh binomial power. `RootData.lifted` applies the congruence to the selected sign rows of the transposed minor.
- [Abscissa](Abscissa.lean) uses the same recurrence for exact and modular coordinates. Given the curve identities in `Law` and the proposed slope, `exclude` applies [Sieve](Sieve.lean) to a list of checked residues. The kernel example `exclude_fifth` needs four residues for one multiple of one undilated shape.
- [Anchor](Anchor.lean) proves that the absolute numerator and denominator of the reduced slope recover the original step and hit. It defines an executable integer test `Anchor.check` and proves `check_required`. This test applies to the two windows with $K\ge13$. The exact span check used for $5\le K\le12$ is part of the open record arithmetic. Only the first 248 positions on each side including zero can matter.
- [LocalPairs](LocalPairs.lean) proves the orthogonality of two triples, including the replacement of a zero factor, from the two symbol laws. The kernel also checks the odd and dyadic residue tables and the unit-bit conversion. The rational valuation map and its laws still need to be connected to these finite checks.
- [QuartetHeight](QuartetHeight.lean) proves the chord, tangent and duplication identities. It bounds the common divisor, proves the primitive factor argument and derives both height product bounds from explicit integer coordinate relations.
- [Quartet](Quartet.lean) proves the halving argument, odd cancellation, integer height bounds and the multiplier cutoff. The multiplier bound for a fixed quartet follows from the explicit hypotheses of `Chart.candidates`. In particular `Chart`, `TwoDescent` and `Primitive` require proofs on the concrete curve. These local lemmas still require instantiation on the curve before they can justify a rejection.

## Remaining inputs

| Argument | Exact role | Mathematical source |
|---|---|---|
| [`SmallCertificate`](PivotAverages.lean) | Use one table for the four shortest masks and the nine-hit search. Both traversals are checked on supplied rows. Both uses need arithmetic proofs. | §§1, 6 |
| [`Certificate 20 101`](Reduction.lean) | Exclude 21 hits starting at 0 with $m_i\le101i$. The traversal and arithmetic are both open in Lean. | §6 |
| [`FixedPivot.Estimates`](FixedPivot.lean) | For each actual five-hit window prove `spec`, `odd` and `dyadic` with common $B,G$ and the explicit fixed-pivot mean $A$. | §§2–3, through (7) |

The [earlier entry points](Main.lean) accepting `Through52`, `Unique52`, `EightRecords`, `ActualFiveWindowEstimates`, `ThreeLocalEstimates` or `Upper` remain available. Their analysis averages over all five choices of pivot and uses $K-5$ windows.

## The finite interface

The parameter `last` counts hits after position zero. `Certificate last stride` requires one table of rows satisfying both conditions below.

1. `Search.check row stride last = true` excludes every list allowed by that table. The small replay proves this for one explicit table. The large search still needs this equality.
2. `Arithmetic last stride row` must prove that each genuine quartet within the window has its bit set. This includes the signed slope and anchor conditions, the height comparison, the local tests and the correspondence between arithmetic shapes and the bits. Both tables still need these proofs.

For the same small table, [`RecordBlock.Arithmetic`](RecordBlocks.lean) requires that every quartet in a record candidate of step at most $2^{3600}$ be allowed. The modular sieve must retain lists as short as five hits. The anchor test allows $5\le k\le12$ if the span is at most $t_k$. In particular the exact limit for five hits is 7.

The [regression tests](../../checks/verify_search.py) compare the bit masks with direct enumeration. The 69 additional shapes in the large search only suggest entries to test. There is no table of complete lists or separate last-step rule.

## Plan for a complete proof

1. **Specialize the two external results.** State OpenAI's [Theorem 2.1 and Lemma 2.4](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf) exactly. Construct the field and weighted places for the actual roots. Check the determinant-one metric, the order-two mark on $[1,9/5)$, the three targets and the mass conditions. Handle a heavy target or a rational mark separately. Prove the first-order estimates, the coordinate-product means and the odd and dyadic inequalities. Combine them with `FixedPivot.weighted_mean_eq` to discharge `FixedPivot.Estimates`.
2. **Certify the tables.** Instantiate the quartet lemmas, prove the concrete descent and odd-divisibility checks, and supply the curve and slope hypotheses of `Abscissa.exclude`. Justify all cleared bits for the two small uses and for the large table. Prove the large traversal by partitioning it into exhaustive initial offsets and checking the subtrees. C++ can generate the witnesses.
3. **Inspect the final type and axiom audit.** A theorem with just the two named OpenAI hypotheses would be a conditional formal proof. A complete proof also needs checked declarations discharging them.
