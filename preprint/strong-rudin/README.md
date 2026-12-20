# The Strong and Super-Strong Rudin Conjectures from OpenAI's Spectral Height Inequality

**Alexey Kravatskiy** · MIRIAI · December 20, 2026

[Preprint, 5 pages](strong-rudin.pdf) · [TeX](strong-rudin.tex) · [Bibliography](references.bib) · [Metadata](arxiv-metadata.txt)

The reduction assumes Theorem 2.1 and Lemma 2.4 of OpenAI's *Absolute spectral height inequalities on the projective line*. It covers the exact maximum for every $N\ge6$ and uniqueness at the record lengths $N\ge8$ after normalization.

- [Computational supplement, 8 pages](../../research/verification/supplement.pdf) and [source](../../research/verification/supplement.tex)
- [Two finite searches and rational checks](../../research/verification/spectral.md)
- [Partial Lean formalization and remaining work](../../lean/StrongRudin/README.md)

## Build

In this directory, run `latexmk -pdf strong-rudin.tex` or use pdfLaTeX, BibTeX and two more passes of pdfLaTeX. The generated `strong-rudin.bbl` is tracked. The main paper builds from `strong-rudin.tex` and `strong-rudin.bbl` alone. Its links to the supplement and code point to a fixed revision.

To build the supplement, run `latexmk -pdf supplement.tex` in [research/verification](../../research/verification/).
