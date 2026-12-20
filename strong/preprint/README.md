# The Strong and Super-Strong Rudin Conjectures from a Spectral Height Inequality

Alexey Kravatskiy · 20 December 2026

[PDF](strong-rudin.pdf) · [LaTeX](strong-rudin.tex) · [Bibliography](references.bib) · [Submission metadata](arxiv-metadata.txt)

We reduce the strong and super-strong Rudin conjectures to the absolute spectral height inequality of OpenAI. Under this input, $1+24n$ maximizes the number of squares among integer arithmetic progressions of every length $N\ge6$. When its count increases at $N\ge8$, it is the unique maximizer up to reversal and common square scaling. The proof combines two finite searches with a height estimate obtained by averaging two successive fourth-root correspondences over five square terms.

This is a separate manuscript on the two sharp conjectures. The [earlier preprint](https://arxiv.org/abs/2611.37753) concerns the square-root bound.

## Build

In this directory with TeX Live, including the AMS classes and microtype, run

```sh
pdflatex -halt-on-error strong-rudin.tex
bibtex strong-rudin
pdflatex -halt-on-error strong-rudin.tex
pdflatex -halt-on-error strong-rudin.tex
```

For the submission archive use only `strong-rudin.tex` and its matching `strong-rudin.bbl` at the archive root. Two pdfLaTeX passes suffice with the supplied bibliography.

```sh
zip -X strong-rudin-arxiv.zip strong-rudin.tex strong-rudin.bbl
```

## Proof status

The [verification files cited in the manuscript](https://github.com/alexlegeartis/RudinConjecture/blob/3736b06471b17aa185cc5eca39222a2f5799541a/strong/verification/spectral.md) record the scalar checks and both finite searches. The [formal theorem and plan](../../lean/StrongRudin/README.md) list seven hypotheses. In particular the spectral upper bound is an explicit input at this stage.
