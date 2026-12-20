# The Strong and Super-Strong Rudin Conjectures from OpenAI's Spectral Height Inequality

**Alexey Kravatskiy** · MIRIAI · December 20, 2026

[Preprint, 7 pages](strong-rudin.pdf) · [TeX](strong-rudin.tex) · [Bibliography](references.bib) · [Metadata](arxiv-metadata.txt)

The reduction assumes Theorem 2.1 and Lemma 2.4 of OpenAI's *Absolute spectral height inequalities on the projective line*. It covers the exact maximum for every $N\ge6$ and uniqueness at the record lengths $N\ge8$ after normalization.

- [Two finite searches and rational checks](../../research/verification/spectral.md)
- [Partial Lean formalization and remaining work](../../lean/StrongRudin/README.md)

The verification paragraph describes the [six-input reduction](../../lean/StrongRudin/Reduction.lean) available at the time of writing. Lean now proves [the determinant input](../../lean/StrongRudin/ThreeColumn.lean). The [current joint theorem](../../lean/StrongRudin/Main.lean) has five inputs. See the [proof crosswalk](../../lean/StrongRudin/CROSSWALK.md) for the status of each step.

## Build

In this directory, run `latexmk -pdf strong-rudin.tex` or use pdfLaTeX, BibTeX and two more passes of pdfLaTeX. The generated `strong-rudin.bbl` is tracked. The main paper builds from `strong-rudin.tex` and `strong-rudin.bbl` alone. Sections 4–6 give the sign matrix argument, the determinant and the two finite searches. The Lean reference points to the previous public revision. Both finite windows use one search rule. The kernel replay of the smaller window checks the search conditional on an external arithmetic table.
