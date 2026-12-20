# Strong and super-strong Rudin in Lean 4

[Preprint](../../preprint/strong-rudin/strong-rudin.pdf) · [Computation record](../../research/verification/spectral.md)

[`StrongRudin.strong_and_super_of_bounds`](Reduction.lean) proves `Claim ∧ SuperClaim` from **six explicit hypotheses**. Its hypothesis `Upper` is the inequality averaged over five-hit windows. Lean then proves the linear upper bound on the step. The working copy uses the same split as the paper. The finite searches cover $13\le K\le21$ and $22\le K\le248$. The determinant applies from $K=249$.

## Replay

From the repository root, with elan and Python 3 installed, run

```sh
bash lean/tools/fetch-cache.sh
bash lean/tools/verify-strong.sh
```

For the full small-window replay, run `bash checks/replay_small.sh` from the root. This needs the pinned Lean toolchain and a C++ compiler with GMP and OpenMP. It has no Mathlib dependency. The compiled run at the base commit used 25.507 seconds for the Lean search and 32.811 seconds overall. Its input is built by [export_small.cpp](../../checks/export_small.cpp) without using the C++ search. The result is an execution of the checker on an external table. The formal certificate requires the kernel equality and the proof that the table is valid.

The [script](../tools/verify-strong.sh) checks the source, builds with warnings treated as errors, prints the joint theorem's type and audits [81 declarations](../tools/StrongAudit.lean). The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. An axiom audit does not discharge hypotheses in a theorem's type.

## New in this revision

- [EightRecords](EightRecords.lean) proves `eightRecords_iff` and `strong_and_super_of_records`. The eight lengths are 8, 13, 16, 23, 27, 36, 41 and 52. The threshold statements imply both small-length results by extension and normalization. The reverse implication uses maximality and uniqueness at the records. Proving the eight thresholds remains necessary.
- [FlagBalance](FlagBalance.lean) proves `heavy_flag`, `rational_mark_balance` and `rational_mark_zero`. The contact and height estimates are explicit hypotheses.
- [TraceRank](TraceRank.lean) proves `rank_from_trace`, including the three bounds on the dimension deficit. [ProjectionRank](ProjectionRank.lean) proves the Frobenius estimate by Cauchy–Schwarz. [SpanningRank](SpanningRank.lean) constructs a symmetric projection by adjoining one vector at a time and proves `rank_from_spanning`. [OddSignRank](OddSignRank.lean) centers the pair bounds and proves `odd_sign_rank`. Its hypotheses include the centered entry bounds, the prime weight bound, the generator count and the column decompositions. To use it for the determinant, these hypotheses still have to be established for the sign matrix of an actual progression.

## Other checked arguments

- [Benchmark](Benchmark.lean) and [Positions](Positions.lean) characterize the indices of squares in $1+24n$. The paper's $t_{j+1}$ is `idx j`. A record is exactly a length $N\ge8$ of the form `idx j + 1`. The proof bounds the inclusive span by $t_K$ and rules out a shifted progression with step 24.
- [Minimum](Minimum.lean) reduces a failure of either claim to a common least counterexample `Short`. Both endpoints are squares and the progression is primitive. [Parity](Parity.lean) proves that $8\mid q$.
- [Window](Window.lean) extracts the first 13 hits within span 155, or 21 hits with $m_i\le101i$. The inclusive endpoint suffices at a record. [Reduction](Reduction.lean) translates the window, counts the translated hits and passes the two possible origins of each quartet to the arithmetic test.
- [Checker](Checker.lean) contains all executable definitions for the two-stage enumeration and uses only Lean core. [Search](Search.lean) proves that the table lookup is invariant under translation, positive dilation and reflection. `complete` proves by induction that an actual list cannot be lost while filtering extensions or counting the remaining candidates. At a complete list `finish` checks a suggested quartet for membership, order and rejection. An incorrect suggestion gives no exclusion. `check_sound` and `Certificate.exclude` use these facts in the main proof.
- [Local](Local.lean) checks the pivot, Plücker and fourth-root identities and the deduction of `five_hit` and `average_five` from local and averaged inequalities. [Gap](Gap.lean) proves $3\log q<32\max(K,249)$ from `Upper` and derives the $2^{4000}$ cutoff.
- [Primes](Primes.lean) proves the prime product bound for the determinant by comparing arbitrary sets of distinct odd primes with a finite sieve checked by the kernel. [Determinant](Determinant.lean) shows that the proposed bounds for a minor are incompatible for **all** $K\ge249$.
- [SignLift](SignLift.lean) separately proves the integral sign congruence by factoring the odd polynomial. Section 5 constructs the same polynomial, up to a factor of eight, by splitting the eleventh binomial power. The matrix argument remains to be connected to this lemma.
- [Anchor](Anchor.lean) proves that the absolute numerator and denominator of the reduced slope recover the original step and hit. It defines an executable integer test `Anchor.check` and proves `check_required`. The joint theorem passes this condition to both searches. Only the first 248 positions on each side including zero can matter.
- [LocalPairs](LocalPairs.lean) proves the orthogonality of two triples, including the replacement of a zero factor, from the two symbol laws. The kernel also checks the odd and dyadic residue tables and the unit-bit conversion. The rational valuation map and its laws still need to be connected to these finite checks.
- [QuartetHeight](QuartetHeight.lean) proves the chord, tangent and duplication identities. It bounds the common divisor, proves the primitive factor argument and derives both height product bounds from explicit integer coordinate relations.
- [Quartet](Quartet.lean) proves the halving argument, odd cancellation, integer height bounds and the multiplier cutoff. The multiplier bound for a fixed quartet follows from the explicit hypotheses of `Chart.candidates`. In particular `Chart`, `TwoDescent` and `Primitive` require proofs on the concrete curve. These local lemmas still require instantiation on the curve before they can justify a rejection.

## Remaining inputs

| Argument | Exact role | Mathematical source |
|---|---|---|
| [`Through52`](Benchmark.lean) | The maximum for $6\le N\le52$ | [González-Jiménez and Xarles, Theorem 1(S)](https://arxiv.org/abs/1301.5122) |
| [`Unique52`](Minimum.lean) | Normalized uniqueness at records through 52 | Theorem 1(SS) of the same paper |
| [`Certificate 12 (fun _ => 155)`](Reduction.lean) | Exclude 13 hits starting at 0 and ending at or before 155. | Section 6, first window |
| [`Certificate 20 (fun i => 101*i) (Search.select Search.leaves)`](Reduction.lean) | Exclude 21 hits starting at 0 with $m_i\le101i$. | Section 6, second window |
| [`Determinant`](Reduction.lean) | For $K\ge249$ construct a nonzero minor with the stated lower and upper bounds using $K-11$ distinct odd primes. | Sections 4 and 5 |
| [`Upper`](Reduction.lean) | $0.021\log q/2\le$ `windowRate K` | Section 3, averaging over windows |

## The finite interface

The parameter `last` counts entries after 0. Each `Certificate` asks for a table `keep` indexed by primitive shapes. The selector for complete lists is fixed in the statement. Lists are stored in reverse order during the search. There are two proof obligations.

1. The kernel must prove `Search.check (Search.lookup keep) bound last pick = true`. The small window never needs a nontrivial witness. For the second window, the selector points to a single forbidden quartet from the recorded witnesses.
2. Prove that `keep` permits every quartet of actual square hits satisfying the stated local hypotheses. These include a primitive positive step divisible by eight, different from 24 and at most $2^{4000}$, at least `last+1` hits in the translated interval, and the anchor conditions at both possible origins. A missing arithmetic certificate may always leave a shape permitted.

[Witness](Witness.lean) and [Leaves](Leaves.lean) depend only on Lean core. The kernel proves `leaves_count` and `leaves_valid` by `decide` on the 288 records. The kernel also proves `deferred_count` for the 157 distinct shapes. This checks the 21 ordered offsets, the bounds, membership and order of the chosen four offsets, their shape after normalization and the condition for deferral. `leaves_closed` proves that each listed branch closes if the recorded shapes are forbidden. The statement that every surviving branch occurs here still needs a proof. Run `python3 checks/verify_leaves.py` from the root for the isolated replay.

The selector is untrusted. Even a positive arithmetic witness outside the current list is useless to `finish`. The [regression tests](../../checks/verify_search.py) include incorrect selectors, boundary indices in packed words and a list which passes the preliminary table. The aggregate C++ counters supply neither of the two proofs.

## Plan for a complete proof

1. **Connect signs and matrices to the hits.** Use the three heaviest columns to bound $K$ in terms of $s$ for $K\ge249$, establish the weight and entry bounds, and apply `odd_sign_rank` to a basis of the odd sign columns. Obtain enough independent columns and construct the minor. Apply the sign congruence, powers of two and Hadamard’s inequality. This would discharge `Determinant`.
2. **Certify the finite cases.** Instantiate the quartet lemmas, verify the concrete descent and odd-divisibility tests, and prove the modular sieve sound. Prove the local shape exclusions, including the distinct deferred shapes named in `deferredShapes`. Prove the equality for the reference checker, for example by a verified packed implementation and a partition into disjoint subtrees. Start with the 13-hit window. Use `eightRecords_iff` to reduce the small-length inputs to eight threshold classifications, including the equality cases.
3. **Derive `Upper`.** State OpenAI's [Theorem 2.1 and Lemma 2.4](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf) precisely. Specialize to the determinant-one metric, the order-two mark on $[1,9/5)$ and the three targets. Check stability including rational marks. Derive the local first-coefficient estimates, both fourth-root averages and the odd, dyadic and archimedean contributions required by `five_hit`. Sum over consecutive windows and apply `spectral_envelope`. This removes `Upper` in favor of just the stated spectral results once all auxiliary lemmas have been proved.
4. **Keep the external interface explicit.** Until compatible formal statements are available, use Theorem 2.1 and Lemma 2.4 as named hypotheses of a future specialization. Importing those declarations still leaves the specialization and all local estimates needed for `Upper`. After the local work, plug the external proofs into that interface and recheck the theorem type and axiom audit.
