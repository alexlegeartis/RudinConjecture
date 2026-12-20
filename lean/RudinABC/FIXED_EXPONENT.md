# Rudin from a single abc exponent below 1/3

This module checks the full exponent range in [Theorem 1](../../preprint/rudin-abc/rudin-abc.pdf). The reduction needs a classical integer $abc$ bound at **one fixed real exponent** $0<\varepsilon<1/3$. The [separate integration](../integration/Unconditional.lean) uses OpenAI’s proof of integer $abc$.

- `uniformIntegerRudin_of_abcAtReal`: if a positive real constant bounds `c / rad(abc)^(1+ε)` over the coprime positive triples `a+b=c`, then a single constant bounds the square count by `C√N` in every integer arithmetic progression of length `N` and any nonzero integer common difference, including negative differences.
- `rudin_of_abcAtReal`: same antecedent, with the original `Qmax(N)=O(√N)` conclusion.
- `formalConjectures_fixed_exponent_abc_implies_rudin`: uses the exact pinned DeepMind `RudinsConjecture.Qmax` and `ABC.radical` expressions. Its hypothesis is that the ordinary integer abc exceptions at that single exponent are finite: finitely many positive pairwise coprime triples `a+b=c` with `rad(abc)^(1+ε)<c`. The finite-exception input implies the real constant via a finite sum, not conversely.

The reusable bridge selects integers `s,t` with `(1+ε)s≤t` and `3t<4s`. It then clears the real exponent into `c^s≤K·rad(abc)^t`. In the already verified Gaussian/Plücker quartic, this gives `M^(4s)≤K·N^{60(s+t)}·M^(3t)`; canceling yields `M≤K·N^{60(s+t)}`. The weighted cut and final root count reuse the existing public definitions and lemmas, passing the new polynomial exponent `30·60(s+t)+15`. The covered progression and the original (Q_{max}) statement are not replaced by a proxy.

## Replay

From the repository root, run `bash lean/tools/verify.sh` in the [pinned workspace](../README.md). The audit checks all three declarations. Their types retain the explicit $abc$ hypothesis.
