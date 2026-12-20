# Lean verification of Rudin's conjecture

## Strong and super-strong conjectures

[The separate StrongRudin project](StrongRudin/README.md) proves both conclusions from seven explicit inputs. Its [main theorem](StrongRudin/Reduction.lean) is a partial formalization. Run `bash lean/tools/verify-strong.sh` after installing the dependencies listed there.

## Unconditional replay

[`integration/Unconditional.lean`](integration/Unconditional.lean) contains two theorems with no $abc$ hypothesis:

- `RudinABC.uniformIntegerRudin`: one constant bounds the square count by $C\sqrt N$ for all integer starting terms and nonzero integer steps.
- `RudinABC.formalConjectures_rudin`: the exact pinned Formal Conjectures `Qmax` square-root Big-O statement.

From the repository root, with elan, Python 3, curl, and patch installed:

```sh
bash lean/integration/openai-abc/verify.sh
```

The script uses Lean 4.34.1, Mathlib `d13f23b723b8a846827a245b89c10fc7d3f11612`, and the [classical $abc$ proof at OpenAI commit `0a7d702ba75d`](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean). It fetches the 507 Lean source modules in that proof's dependency closure and builds them together with the Rudin reduction in a temporary project. A small compatibility patch adds the explicit finiteness arguments required by this Mathlib revision. It leaves the original conditional project unchanged.

The [reference replay](https://github.com/alexlegeartis/RudinConjecture/actions/runs/49099745931) checked both final declarations. The axiom audit accepts only `propext`, `Classical.choice`, and `Quot.sound`. The strong $24n+1$ maximizer conjecture is outside the result.

## Original conditional project

Lean 4 formalization of Alexey Kravatskiy's [preprint proof at 8dc8f1d](https://github.com/alexlegeartis/RudinConjecture/blob/8dc8f1d21c697c9f304612843091fa36e269439a/preprint/rudin-abc.tex), following its Gaussian factorization, Plücker, weighted-cut and CRT argument for any one fixed real exponent 0 < ε < 1/3. The corresponding abc bound is an explicit hypothesis. The stronger 24n+1 maximizer conjecture is not part of this formalization.

- [Full fixed-exponent verification](FIXED_EXPONENT.md): the three endpoints state the uniform bound and the exact pinned `Qmax` formulation under the abc bound at any one fixed `0 < ε < 1/3`.
- `RudinABC.uniformIntegerRudin_of_classicalABC`: one bound `C * sqrt N` for the squares in every length-N progression with signed integer starting term and nonzero signed integer difference.
- `RudinABC.formalConjectures_abc_implies_rudin`: the exact ordinary `RudinsConjecture.Qmax` Big-O type from [Google DeepMind Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/tree/ea8e3e198ded6fc73efb7f5653b74b28ac4ae1a8), with the precise classical abc finite-exceptions statement as an explicit hypothesis.
- [English ↔ Lean crosswalk](CROSSWALK.md): declaration-by-declaration correspondence and technical representations.

## Replay

Use [elan](https://github.com/leanprover/elan) with the included `lean-toolchain`. The lock file pins Lean v4.33.1 / 819816b2 and Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. In this directory:

```sh
# Optional: skip compiling Mathlib by downloading compiled imported dependencies.
./tools/fetch-cache.sh
./tools/verify.sh --clean
```

`verify.sh` checks the proof sources, builds the project, and audits the declarations with `#print axioms`. Only the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound` are admitted by the audit. Neither `sorryAx` nor an axiom for abc is a dependency.

`CanonicalDefinitions.lean` contains only the four definitions copied verbatim from the pinned DeepMind revision, with its Apache-2.0 attribution. It contains none of that repository's conjecture stubs. Check the exact source pins with:

```sh
python3 tools/extract_pinned_definitions.py --check RudinABC/CanonicalDefinitions.lean
```

The standalone proof verifies the exact named upstream statement with those definitions. For a downstream replay **inside** the original Formal Conjectures environment, use `integration/CheckDeepMind.lean` with both packages at the pinned revisions. It imports `RudinABC.Main` rather than `RudinABC` to avoid redeclaring the four upstream definitions. The combined full-upstream application was not part of the standalone local replay.
