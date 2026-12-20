# Strong and super-strong Rudin in Lean 4

[Preprint](../../preprint/strong-rudin/strong-rudin.pdf) · [Computation record](../../research/verification/spectral.md)

[`StrongRudin.strong_and_super_of_bounds`](Reduction.lean) proves `Claim ∧ SuperClaim` from **seven explicit hypotheses**. Its hypothesis `Upper` is the inequality averaged over five-hit windows. Lean then proves the linear upper bound on the step. The working copy uses the same split as the paper. The finite searches cover $13\le K\le21$ and $22\le K\le248$. The determinant applies from $K=249$.

## Replay

From the repository root, with elan and Python 3 installed, run

```sh
bash lean/tools/fetch-cache.sh
bash lean/tools/verify-strong.sh
```

The [script](../tools/verify-strong.sh) checks the source, builds with warnings treated as errors, prints the joint theorem's type and audits [33 declarations](../tools/StrongAudit.lean). The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. An axiom audit does not discharge hypotheses in a theorem's type.

## What Lean proves

- [Benchmark](Benchmark.lean) and [Positions](Positions.lean) characterize the indices of squares in $1+24n$. The paper's $t_{j+1}$ is `idx j`. A record is exactly a length $N\ge8$ of the form `idx j + 1`. The proof bounds the inclusive span by $t_K$ and rules out a shifted progression with step 24.
- [Minimum](Minimum.lean) reduces a failure of either claim to a common least counterexample `Short`. Both endpoints are squares and the progression is primitive. [Parity](Parity.lean) proves that $8\mid q$.
- [Records](Records.lean) turns either surviving index list into five hits in eight terms and applies the small-length theorem. [Window](Window.lean) extracts 21 hits with offsets $m_i\le101i$. [Reduction](Reduction.lean) combines the three ranges of $K$.
- [Local](Local.lean) checks the pivot, Plücker and fourth-root identities and the deduction of `five_hit` and `average_five` from local and averaged inequalities. [Gap](Gap.lean) proves $3\log q<32\max(K,249)$ from `Upper` and derives the $2^{4000}$ cutoff.
- [Primes](Primes.lean) proves both product bounds by comparing arbitrary sets of distinct odd primes with a finite sieve checked by the kernel. [Determinant](Determinant.lean) shows that the proposed bounds for a minor are incompatible for **all** $K\ge249$.
- [SignLift](SignLift.lean) separately proves the integral sign congruence by factoring the odd polynomial. Section 5 constructs the same polynomial, up to a factor of eight, by splitting the eleventh binomial power. The matrix argument remains to be connected to this lemma.

## Remaining inputs

| Argument | Exact role | Mathematical source |
|---|---|---|
| [`Through52`](Benchmark.lean) | The maximum for $6\le N\le52$ | [González-Jiménez and Xarles, Theorem 1(S)](https://arxiv.org/abs/1301.5122) |
| [`Unique52`](Minimum.lean) | Normalized uniqueness at records through 52 | Theorem 1(SS) of the same paper |
| [`Early`](Reduction.lean) | For $13\le K\le21$ and $q\le2^{4000}$, the hit list is the benchmark or its reflection. | Section 6, inclusive search |
| [`PrimeFloor`](Reduction.lean) | For $22\le K\le248$ exhibit 17 distinct odd primes whose product times eight divides $q$. | Section 4 |
| [`ExcludeWindow`](Reduction.lean) | Rule out 21 hits with $m_i\le101i$ in the prescribed step range for $22\le K\le248$. | Section 6, prefix search |
| [`Determinant`](Reduction.lean) | For $K\ge249$ construct a nonzero minor with the stated lower and upper bounds using $K-11$ distinct odd primes. | Sections 4 and 5 |
| [`Upper`](Reduction.lean) | $0.021\log q/2\le$ `windowRate K` | Section 3, averaging over windows |

## Plan for a complete proof

1. **Connect signs and matrices to the hits.** Prove the prime-factor counts in Section 4 from the sign matrix. Obtain enough independent columns and construct the minor. Apply the sign congruence, powers of two and Hadamard’s inequality. This would discharge `PrimeFloor` and `Determinant`.
2. **Certify the finite cases.** Prove the quartet exclusion criterion, including the local descent, saturation, height and multiplier bounds. Have the search emit witnesses for excluded quartets and a partition of the search into subtrees. Prove a Lean checker sound for each witness and prove that the partition covers every allowed continuation. Replay the nine small searches before the larger 21-hit search. The C++ totals alone cannot justify `Early` or `ExcludeWindow`. The unrestricted length-52 result also needs its own formal proof, including the equality cases, to remove `Through52` and `Unique52`.
3. **Derive `Upper`.** State OpenAI's [Theorem 2.1 and Lemma 2.4](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf) precisely. Specialize to the determinant-one metric, the order-two mark on $[1,9/5)$ and the three targets. Check stability including rational marks. Derive the local first-coefficient estimates, both fourth-root averages and the odd, dyadic and archimedean contributions required by `five_hit`. Sum over consecutive windows and apply `spectral_envelope`. This removes `Upper` in favor of just the stated spectral results once all auxiliary lemmas have been proved.
4. **Keep the external interface explicit.** Until compatible formal statements are available, use Theorem 2.1 and Lemma 2.4 as named hypotheses of a future specialization. Importing those declarations still leaves the specialization and all local estimates needed for `Upper`. After the local work, plug the external proofs into that interface and recheck the theorem type and axiom audit.
