# Computations and research notes

The [strong Rudin preprint](../preprint/strong-rudin/strong-rudin.pdf) uses the following results.

| Input | Proof | Implementation |
|---|---|---|
| Number of prime factors of the step | [Supplement, Section 1](verification/supplement.pdf) | [Scalar checks](notes/check_step.py) |
| Inclusive records and the 21-hit window | [Supplement, Section 2](verification/supplement.pdf) | [Search](verification/rank_window.cpp) and [quartet test](verification/quartet.hpp) |
| Normalized determinant inequality | [Supplement, Section 3](verification/supplement.pdf) | [Rational enclosures](tests/check_spectral.py) |
| Constants in the spectral argument | [Preprint](../preprint/strong-rudin/strong-rudin.pdf) | [Local and scalar checks](tests/check_spectral.py) |

Read the [computation record](verification/spectral.md) for the exact parameters, reference results and installation requirements. From the repository root, run

```sh
make -C research check-spectral-full THREADS=7
```

[Supplement source](verification/supplement.tex) · [Lean status](../lean/StrongRudin/README.md)

## Archive

The [research archive](ARCHIVE.md) and [working notes](WORKING.md) preserve earlier results, experiments and proof attempts. In archived TeX and PDF files, read paths starting with `strong/` as `research/`. The current proof can be read independently of those notes.
