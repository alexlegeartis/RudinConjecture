# Rudin's conjecture on squares in arithmetic progressions

**Rudin's original conjecture is now proved unconditionally in Lean.** There is an absolute constant $C$ such that every integer arithmetic progression of length $N$ and nonzero common difference contains at most $C\sqrt{N}$ squares.

[Lean proof](lean/integration/Unconditional.lean) · [Replay instructions](lean/README.md#unconditional-replay) · [Build and axiom audit](https://github.com/alexlegeartis/RudinConjecture/actions/runs/49099745931) · [Original preprint](https://arxiv.org/abs/2611.37753)

## From a conditional proof to an unconditional one

**27 November 2026.** We proved the square-root bound assuming the classical abc conjecture and [published the proof](https://github.com/alexlegeartis/RudinConjecture/commit/0b9ea71b22ce178ce0cc22741ac3720caa3991cd). The argument uses Gaussian factorization to turn five representations of an integer as a sum of two squares into quartic equations. The abc bound controls the common difference, and a count of square roots modulo that difference gives the result. Later that day we [formalized the implication in Lean 4](https://github.com/alexlegeartis/RudinConjecture/commit/3fd777450db94362b38a173a2b0652daca43a6e7), with abc as an explicit hypothesis.

**7 December 2026.** Levent Alpöge [announced a proof of abc](https://x.com/__alpoge__/status/2130080183470411888) with an unnamed collaborator. The [archive released with the announcement](https://alpo.ge/statements_only.tar.gz) contained Lean statements but no proofs, so it did not supply the missing input for our formalization.

**11 December 2026.** OpenAI released [its abc preprint](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/paper.pdf) and [the Lean proof of classical abc over the integers](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean). Andrew Sutherland [independently checked the formalization](https://math.mit.edu/~drew/abc/#classicalabc).

**13 December 2026.** We plugged OpenAI's Lean proof of abc into our November implication. The [combined build](https://github.com/alexlegeartis/RudinConjecture/actions/runs/49099745931) checks both the uniform bound for integer progressions and the exact `Qmax` statement from Formal Conjectures. Both depend only on `propext`, `Classical.choice`, and `Quot.sound`.

The [strong form of Rudin's conjecture](https://github.com/alexlegeartis/RudinConjecture/tree/strong-rudin/strong), which asks whether $1,25,49,\ldots$ always attains the exact maximum for $N\ge6$, remains open.

## Reproduce the proof

From the repository root, run:

```sh
bash lean/integration/openai-abc/verify.sh
```

The [original conditional Lean project](lean/README.md#original-conditional-project) and [preprint source](preprint/README.md) are preserved.

## Credits and citation

Alexey Kravatskiy posed the problem. OpenAI's Dot proposed the route through abc and helped develop and formalize the conditional proof. OpenAI supplied the separate proof of abc.

Alexey Kravatskiy, [*Rudin's Conjecture on Squares in Arithmetic Progressions from the abc Conjecture*](https://arxiv.org/abs/2611.37753), arXiv:2611.37753, 27 November 2026. For the unconditional conclusion, cite OpenAI's abc proof as well. See [citation metadata](CITATION.cff).
