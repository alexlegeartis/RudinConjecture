# Computations and research notes

The [strong Rudin preprint](../preprint/strong-rudin/strong-rudin.pdf) uses the following results.

| Input | Proof | Implementation |
|---|---|---|
| Number of prime factors of the step | [Section 4](../preprint/strong-rudin/strong-rudin.pdf) | [Scalar checks](notes/check_step.py) |
| Four record masks and the 9-hit and 21-hit windows | [Section 6](../preprint/strong-rudin/strong-rudin.pdf) | [Search](verification/rank_window.cpp) and [quartet test](verification/quartet.hpp) |
| Determinant at $K=249$ and its growth | [Section 5](../preprint/strong-rudin/strong-rudin.pdf) | [Rational enclosures](tests/check_spectral.py) |
| Constants in the spectral argument | [Preprint](../preprint/strong-rudin/strong-rudin.pdf) | [Local and scalar checks](tests/check_spectral.py) |

Read the [computation record](verification/spectral.md) for the exact parameters, reference results and installation requirements. From the repository root, run

```sh
make -C research check-spectral-full THREADS=7
```

[Preprint source](../preprint/strong-rudin/strong-rudin.tex) · [Lean status](../lean/StrongRudin/README.md)

## Archive

The [research archive](ARCHIVE.md) and [working notes](WORKING.md) preserve earlier results, experiments and proof attempts. In archived TeX and PDF files, read paths starting with `strong/` as `research/`. The current proof can be read independently of those notes.
