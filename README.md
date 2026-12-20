# The strong and super-strong Rudin conjectures

**A computer-assisted reduction to a spectral height inequality** · Alexey Kravatskiy · 20 December 2026

[Read the preprint](strong/preprint/strong-rudin.pdf) · [LaTeX source](strong/preprint/strong-rudin.tex) · [Computational checks](strong/verification/spectral.md) · [Lean status and plan](lean/StrongRudin/README.md)

Write $Q_{24}(N)$ for the number of squares among $1+24n$, $0\le n<N$. We take the maximum over all integer arithmetic progressions of length $N$ with nonzero common difference. Zero counts as a square.

Assuming [OpenAI, *Absolute spectral height inequalities on the projective line*, Theorem 2.1 and Lemma 2.4](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf), the draft gives the two statements in one argument.

- **Strong Rudin.** The maximum equals $Q_{24}(N)$ for every $N\ge6$.
- **Super-strong Rudin.** If $N\ge8$ and $Q_{24}(N)>Q_{24}(N-1)$, the unique maximizer up to reversal and common square scaling is $1+24n$.

The same least-counterexample argument handles both statements by including the final benchmark position in the span bound. It uses the [published classification through length 52](https://arxiv.org/abs/1301.5122), the two finite searches and a weighted sign determinant. The spectral estimate supplies the opposite bound on the common difference.

## Verification

The [Lean theorem](lean/StrongRudin/Reduction.lean) proves the joint deduction from seven stated inputs. Its [audit](lean/tools/StrongAudit.lean) and the two searches can be replayed separately after installing the dependencies linked above.

```sh
make -C strong check-spectral-full THREADS=7
bash lean/tools/verify-strong.sh
```

The spectral inequality and its use here await formal verification. [OpenAI's scope statement](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/lean/docs/385.md) describes which results accompany the release in Lean.

## Original square-root bound

The [November paper](https://arxiv.org/abs/2611.37753) deduces $Q(N)=O(\sqrt N)$ from integer abc. The [unconditional Lean proof](lean/integration/Unconditional.lean) uses the separate formalization of integer abc. See the [successful replay](https://github.com/alexlegeartis/RudinConjecture/actions/runs/49099745931), [original source](preprint/README.md) and [chronology](https://github.com/alexlegeartis/RudinConjecture/blob/dc7ea4188c1b8a3605b9d451f88418ac24a5f52c/README.md).

## Credits

Alexey Kravatskiy proposed applying arithmetic tensor geometry to the strong conjecture. OpenAI's Dot and ChatGPT developed the argument, wrote the code and prepared the manuscript under his direction. See [citation metadata](CITATION.cff) and the [research archive](strong/README.md).
