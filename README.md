# Rudin's conjecture on squares in arithmetic progressions

**Lean verifies the original square-root bound unconditionally.** There is an absolute constant $C$ such that any length-$N$ integer arithmetic progression with nonzero common difference contains at most $C\sqrt N$ squares.

[Unconditional Lean theorems](lean/integration/Unconditional.lean) · [Replay instructions](lean/README.md#unconditional-replay) · [Verified build and axiom audit](https://github.com/alexlegeartis/RudinConjecture/actions/runs/49099745931) · [Original preprint (PDF)](preprint/rudin-abc.pdf)

## Proof

Alexey Kravatskiy's November 2026 preprint proves the bound from an explicit classical $abc$ hypothesis. Its argument uses five representations of the same integer as a sum of two squares. Gaussian factorization and the Plücker relation give quartic equations to which $abc$ applies. A weighted cut argument bounds the common difference polynomially, and counting roots modulo that difference gives the square-root bound. The [preprint introduction](preprint/rudin-abc.pdf#page=1) explains how this differs from earlier approaches.

The unconditional Lean build composes that implication with [OpenAI's Lean proof of classical integer $abc$](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/lean/OAI/NumberTheory/ABC/Main.lean). The $abc$ source was [independently checked by Andrew Sutherland](https://math.mit.edu/~drew/abc/#classicalabc). No conjecture is supplied as a Lean hypothesis in either final theorem. Both depend only on `propext`, `Classical.choice`, and `Quot.sound`.

The stronger claim that $1,25,49,\ldots$ always attains the exact maximum for $N\ge6$ is **not** proved here. See the [separate Strong Rudin research notes](https://github.com/alexlegeartis/RudinConjecture/tree/strong-rudin/strong).

## Contributions and AI use

Alexey Kravatskiy posed the problem and asked whether the Riemann hypothesis could be used to prove Rudin’s conjecture. OpenAI’s Dot, using GPT-6.2 Astra with Ultra reasoning effort, proposed the route through the classical $abc$ conjecture and developed and formalized the reduction. The independently released proof of $abc$ is due to OpenAI.

## Build and citation

Run `bash lean/integration/openai-abc/verify.sh` from the repository root for the unconditional replay. The original conditional Lean project and the [LaTeX source](preprint/README.md) remain available. Build the original PDF with `cd preprint && latexmk -pdf rudin-abc.tex`.

Alexey Kravatskiy, *Rudin's Conjecture on Squares in Arithmetic Progressions from the abc Conjecture*, preprint, November 2026. Cite the published $abc$ proof separately when citing the unconditional conclusion. See [citation metadata](CITATION.cff).
