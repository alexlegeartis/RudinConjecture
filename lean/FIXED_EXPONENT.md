# Rudin from a single abc exponent below 1/3

This module checks the full exponent range in Theorem 1 of [Rudin's Conjecture on Squares in Arithmetic Progressions from the abc Conjecture](https://github.com/alexlegeartis/RudinConjecture/blob/ec94f628109107ad11b5e412842b76f99158cfd1/preprint/rudin-abc.tex#L43-L59). The preceding Lean package at [3fd777450db94362b38a173a2b0652daca43a6e7](https://github.com/alexlegeartis/RudinConjecture/tree/3fd777450db94362b38a173a2b0652daca43a6e7/lean) independently verified the full classical abc implication via the particular choice `ε=1/4`. The new statement is stronger: **any one fixed real** `0<ε<1/3` suffices, with no assumption at smaller exponents. It is still conditional. It does not claim unconditional Rudin or the stronger exact extremal progression conjecture.

- `uniformIntegerRudin_of_abcAtReal`: if a positive real constant bounds `c / rad(abc)^(1+ε)` over the coprime positive triples `a+b=c`, then a single constant bounds the square count by `C√N` in every integer arithmetic progression of length `N` and any nonzero integer common difference, including negative differences.
- `rudin_of_abcAtReal`: same antecedent, with the original `Qmax(N)=O(√N)` conclusion.
- `formalConjectures_fixed_exponent_abc_implies_rudin`: uses the exact pinned DeepMind `RudinsConjecture.Qmax` and `ABC.radical` expressions. Its hypothesis is that the ordinary integer abc exceptions at that single exponent are finite: finitely many positive pairwise coprime triples `a+b=c` with `rad(abc)^(1+ε)<c`. The finite-exception input implies the real constant via a finite sum, not conversely.

The reusable bridge selects integers `s,t` with `(1+ε)s≤t` and `3t<4s`. It then clears the real exponent into `c^s≤K·rad(abc)^t`. In the already verified Gaussian/Plücker quartic, this gives `M^(4s)≤K·N^{60(s+t)}·M^(3t)`; canceling yields `M≤K·N^{60(s+t)}`. The weighted cut and final root count reuse the existing public definitions and lemmas, passing the new polynomial exponent `30·60(s+t)+15`. The covered progression and the original (Q_{max}) statement are not replaced by a proxy.

Replay with Lean 4.33.1, Mathlib revision `0df444a360eaa60ab8c11dca51a86af692955474`, and all pinned Rudin modules (through `RudinABC.PinnedDeepMind`) built into the import path. From the Mathlib Lake environment:

```sh
lake env bash -ec 'export LEAN_PATH="$LEAN_PATH:$1"; lean -j 1 -M 3100 "$2"' _ /absolute/path/to/built/pinned/Rudin/lean /absolute/path/to/FixedExponent.lean
```

The three endpoints use only `propext`, `Classical.choice` and `Quot.sound`; no proof placeholders, generated native axioms, or extra mathematical assumptions. The only open claim is the explicit abc antecedent.
