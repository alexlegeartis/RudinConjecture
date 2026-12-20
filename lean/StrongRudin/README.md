# Formalizing the strong and super-strong Rudin conjectures

The current Lean theorem proves both conclusions **from seven explicit hypotheses**. The reduction from the OpenAI spectral theorem to these conclusions is still a paper argument. In particular, the spectral theorem is much earlier in the proof than the hypothesis `Upper`.

## Replay

Use the toolchain and manifest in `lean/`. From that directory, with elan and Python 3 installed, run

```bash
lake exe cache get $(sed -n 's/^import \(Mathlib\.[[:alnum:]_.]*\)$/\1/p' StrongRudin/*.lean RudinABC/{Normalize,Statements}.lean | sort -u)
bash tools/verify-strong.sh
```

The script checks the sources, builds `StrongRudin` with warnings treated as errors, prints the main theorem's type and checks the declarations in [the audit](../tools/StrongAudit.lean). It allows only `propext`, `Classical.choice` and `Quot.sound` as axioms. The hypotheses below are arguments of the theorem.

## What Lean checks

[Benchmark](Benchmark.lean) uses the signed integer count `RudinABC.QZ`, including zero. Explicit square roots give a strictly increasing sequence of benchmark indices. The resulting lower bound on the count implies the **inclusive** span bound and both finite span estimates. The zero-based `idx j` corresponds to $t_{j+1}$ in the paper.

[Minimum](Minimum.lean) reduces a failure of either conclusion to a single predicate `Short`. It proves that both endpoints are hits and removes a nontrivial squarefree gcd in the equality case. The two conclusions are `Claim` (the upper bound, attained by definition) and `SuperClaim` (the exact equality criterion at records). A record means $N\ge8$ and $Q_{24}(N-1)<Q_{24}(N)$.

[Reduction](Reduction.lean) finds a 21-hit window with every prefix bounded, rules out the eight-term equality block using `Unique52` and compares both bounds on $\log q$. Its endpoint is `StrongRudin.strong_and_super_of_bounds`.

[Local](Local.lean) separately verifies the pivot, cross-ratio and fourth-root identities, the odd gain arithmetic, the contact estimate from the sign split and the combination of local estimates into `five_hit`. They are building blocks for `Upper`. They do not establish the local estimates themselves.

## Remaining inputs

| Lean hypothesis | Scope | Paper input |
|---|---|---|
| `Through52` | Upper bound for $6\le N\le52$ | [González-Jiménez and Xarles, Theorem 1(S)](https://arxiv.org/abs/1301.5122) |
| `Unique52` | Normalized uniqueness at records through 52 | Theorem 1(SS) of the same paper |
| `Early` | Eight-term equality block for $13\le K\le21$ under the search cap | Inclusive enumeration |
| `PrimeFloor` | $q\ge4\cdot10^{23}$ for $K\ge22$ | [Prime-factor theorem, Section 3](../../strong/notes/strong-rudin.pdf) |
| `ExcludeWindow` | Exclusion of the 21-hit window for $22\le K<220$ under the search cap | Second enumeration |
| `Determinant` | Lower bound for $K\ge220$ | [Weighted sign determinant](../../strong/notes/weighted-signs.pdf) with the new parameters |
| `Upper` | Upper bound for all $K\ge13$ | Spectral estimate, five-hit average and scalar bounds |

Both search caps are $2^{4000}$. The [computation record](../../strong/verification/spectral.md) describes the external checks. `Short` still allows a nonstandard translate with step 24 and arbitrary positive steps. The parity argument and exclusion of that translate must therefore be proved when discharging these inputs.

## Plan for the same proof

1. Finish the elementary part. Prove the exact benchmark enumeration, the residue-class bounds, divisibility by eight and the strict gap for translates of step 24. Use the ordered indices from `window_of_short` to handle the overlapping five-term averages. Formalize rational enclosures for the scalar inequalities.
2. Prove the prime-factor and determinant estimates. Reuse the sign columns in both arguments. Turn the finite rank bounds and the prime sums into kernel-checked inequalities.
3. Give the two searches a checked certificate format. Prove the implications from a forbidden quartet to a rejected prefix, then check coverage of the search and the local elliptic-curve certificates. A transcript or a hash alone cannot discharge `Early` or `ExcludeWindow`. The two published length-52 results also need formal proofs for a theorem conditional solely on the spectral input.
4. State the specialized order-two inequality with the three rational targets and the exact metric. Prove the local different estimates, finite branch averages, sign cases and archimedean bound leading to `five_hit`. Connect that result to `Upper`.
5. Derive the specialization from [OpenAI, Theorem 2.1 and Lemma 2.4](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf), including the rational stability case. Formalizing the full spectral theorem is a separate project involving first-order local coefficients, the adelic height formalism and the global spectral inequality. The existing [integer abc replay](../integration/Unconditional.lean) proves the ordinary square-root bound and supplies none of these spectral results.
