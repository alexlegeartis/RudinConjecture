# Rudin's conjectures on squares in arithmetic progressions

| Question | Preprint | Lean 4 |
|---|---|---|
| How many squares can $N$ terms contain? | [Rudin's conjecture from the abc conjecture](preprint/rudin-abc/rudin-abc.pdf) | [RudinABC](lean/RudinABC/) · [proof with OpenAI's integer abc theorem](lean/integration/Unconditional.lean) |
| Which progression attains the maximum? | [The Strong and Super-Strong Rudin Conjectures from OpenAI's Spectral Height Inequality](preprint/strong-rudin/strong-rudin.pdf) | [StrongRudin](lean/StrongRudin/) · [seven remaining inputs](lean/StrongRudin/README.md#remaining-inputs) |

[Preprint sources](preprint/) · [Lean workspace](lean/) · [Computations and research notes](research/)

## Strong and super-strong Rudin

The second paper gives one computer-assisted reduction to [OpenAI's absolute spectral height inequality, Theorem 2.1 and Lemma 2.4](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Absolute-spectral-height-inequalities-on-the-projective-line-December-14-2026/paper.pdf). Under these hypotheses, $1+24n$ attains the maximum for every $N\ge6$. At each $N\ge8$ where its count increases, it is the unique maximizer up to reversal and common square scaling.

The [computational supplement](research/verification/supplement.pdf) proves the prime-factor bound, the criterion for discarding quartets in the two searches and the determinant estimate. The [computation record](research/verification/spectral.md) gives the search ranges, counts and replay instructions. The [Lean theorem](lean/StrongRudin/Reduction.lean) still assumes seven inputs, including the upper bound on the step obtained from the spectral argument.

## Reproduce the results

From the repository root, follow the [Lean setup](lean/README.md) and the [computation requirements](research/verification/spectral.md).

```sh
bash lean/tools/fetch-cache.sh
bash lean/tools/verify.sh
bash lean/tools/verify-strong.sh
make -C research check-spectral-full THREADS=7
```

The ordinary square-root theorem has a [separate unconditional replay](lean/RudinABC/README.md#unconditional-replay) on the toolchain used for the integer $abc$ proof.

## Contributions and AI use

Alexey Kravatskiy posed the ordinary problem and suggested applying arithmetic tensor geometry to the strong problem. He also asked about uniqueness. OpenAI's Dot developed the original reduction to $abc$ and its Lean proof. Dot and ChatGPT developed the spectral reduction, prepared the text and code, ran the computations and formalized parts of the argument. Each paper gives its own acknowledgments.
