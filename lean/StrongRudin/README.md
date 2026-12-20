# Strong and super-strong Rudin in Lean 4

[Preprint](../../preprint/strong-rudin/strong-rudin.pdf) · [Computational supplement](../../research/verification/supplement.pdf) · [Computation record](../../research/verification/spectral.md)

[`StrongRudin.strong_and_super_of_bounds`](Reduction.lean) proves `Claim ∧ SuperClaim` from **seven explicit hypotheses**. In particular, `Upper` is the bound on the common difference at the *end* of the spectral calculation. A Lean proof from OpenAI's spectral height inequality would have to derive that bound.

## Replay

From the repository root, with elan and Python 3 installed, run

```sh
bash lean/tools/fetch-cache.sh
bash lean/tools/verify-strong.sh
```

The [script](../tools/verify-strong.sh) checks the source, builds with warnings treated as errors, prints the joint theorem's type and audits [25 declarations](../tools/StrongAudit.lean). The only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`. An axiom audit does not discharge hypotheses in a theorem's type.

## What Lean proves

- [Benchmark](Benchmark.lean) and [Positions](Positions.lean) characterize the indices of squares in $1+24n$. The paper's $t_{j+1}$ is `idx j`. A record is exactly a length $N\ge8$ of the form `idx j + 1`. The proof bounds the inclusive span by $t_K$ and rules out a shifted progression with step 24.
- [Minimum](Minimum.lean) reduces a failure of either claim to a common least counterexample `Short`. Both endpoints are squares and the progression is primitive. [Parity](Parity.lean) proves that $8\mid q$.
- [Records](Records.lean) turns either surviving index list into five hits in eight terms and applies the small-length theorem. [Reduction](Reduction.lean) extracts the 21-hit window and combines the three ranges of $K$.
- [Gap](Gap.lean) proves the large-range contradiction, including the comparison on $5\le x\le11.7$ for $x=(\log q-1)/K$. Only the normalized determinant estimate and the two bounds on $\log q$ enter this step.
- [Local](Local.lean) separately checks the pivot, Plücker and fourth-root identities, two averaging lemmas and the deduction of `five_hit` from local estimates. Those estimates still need proofs. This file supplies lemmas for the future proof of `Upper`.

## Remaining inputs

| Argument | Exact role | Mathematical source |
|---|---|---|
| [`Through52`](Benchmark.lean) | The maximum for $6\le N\le52$ | [González-Jiménez and Xarles, Theorem 1(S)](https://arxiv.org/abs/1301.5122) |
| [`Unique52`](Minimum.lean) | Normalized uniqueness at records through 52 | Theorem 1(SS) of the same paper |
| [`Early`](Reduction.lean) | For $13\le K\le21$ and $q\le2^{4000}$, the hit list is the benchmark or its reflection. | Supplement Section 2, inclusive search |
| [`PrimeFloor`](Reduction.lean) | $q\ge4\cdot10^{23}$ for $K\ge22$, also $\log q\ge5K+1$ for $K\ge220$ | Supplement Section 1 and the primorial estimate |
| [`ExcludeWindow`](Reduction.lean) | No 21 hits with offsets $m_i\le90i$ in the specified step range for $22\le K<220$ | Supplement Section 2, prefix search |
| [`Determinant`](Reduction.lean) | For $220\le K<1000$ and $x\ge5$, prove $x\ge 13.8-21/x-(9\sqrt{x}+8)/x^2$. | Supplement Section 3 |
| [`Upper`](Reduction.lean) | $\log q<2565+2\max(0,K-220)$ | Main paper, spectral estimate through the average over windows |

## Plan for a complete proof

1. **Prove the scalar and matrix bounds.** Formalize rational enclosures for the logarithm and square root used by [the scalar checks](../../research/tests/check_spectral.py). Prove the sign matrix estimates, the primorial bound, the determinant divisibility and the two integral bounds. Specialize them to `Short` to remove `PrimeFloor` and `Determinant`.
2. **Certify the finite cases.** Prove the quartet exclusion criterion, including the local descent, saturation, height and multiplier bounds. Have the search emit witnesses for excluded quartets and a partition of the search into subtrees. Prove a Lean checker sound for each witness and prove that the partition covers every allowed continuation. Replay the nine small searches before the larger 21-hit search. The C++ totals alone cannot justify `Early` or `ExcludeWindow`. The unrestricted length-52 result also needs its own formal proof, including the equality cases, to remove `Through52` and `Unique52`.
3. **Derive `Upper`.** State OpenAI's [Theorem 2.1 and Lemma 2.4](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf) precisely. Specialize to the determinant-one metric, the order-two mark on $[1,9/5)$ and the three targets. Check stability including rational marks. Derive the local first-coefficient estimates, both fourth-root averages and the odd, dyadic and archimedean contributions required by `five_hit`. Sum over consecutive windows and verify the scalar envelope. This removes `Upper` in favor of just the stated spectral results once all auxiliary lemmas have been proved.
4. **Close the external dependency.** The [companion Lean release](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/385.md) does not supply the absolute spectral height inequality. Formalizing the arithmetic tensor comparison and spectral theorem is a separate project. The desired final declaration has type `Claim ∧ SuperClaim` with no mathematical hypotheses. Recheck its type and axiom dependencies in a clean build.

The first milestone is a verified reduction with only the two named OpenAI results as hypotheses. The last step is needed for an unconditional Lean proof.
