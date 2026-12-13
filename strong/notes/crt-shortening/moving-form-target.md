# An explicit moving-form target for all lengths

**Conditional result.** Strong Rudin at every length follows from the following numerical instance of Theorem B of [OpenAI, *The abc conjecture*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex): its constant \(C_{1,8,1/5}\) can be taken to be at most **288**, over \(\mathbb Q\). This is sufficient, not necessary. The preprint's statement does not supply that value. No new unconditional conclusion follows from this note alone.

The input inequality is
\[
  (29/5)\,h(P)\ \le\ N_{\mathbb Q}(F,P)+288(1+h(F))
\]
for squarefree rational binary forms of degree eight at rational points off the roots, with the normalization of Theorem B. The argument below only uses products of eight primitive integral linear factors.

## A clustered packet and a translated form

Use [the existing finite and weighted determinant bounds](../primitive-window.md) on a least counterexample. In primitive normalization there are \(K\ge53\) positive square hits at integers \(n_1<\cdots<n_K\) of span \(M<3K^2/8\). The step \(q>0\) satisfies \(q>10^{3135}\). For \(K\ge500\) the [weighted bound](../weighted-signs.pdf) gives \(\log q>7220+8(K-500)\). These are bounds from the existing argument, not new computations. Eight consecutive hits can be selected with span \(L\le7M/(K-7)<21K^2/[8(K-7)]\), because each difference of consecutive positions enters at most seven packet spans. Write these eight positions \(b_0<\cdots<b_7\).

Put \(z_j=b_j+j\), so \(|z_i-z_j|\ge1+|b_i-b_j|\) for \(i\ne j\). The eight \(z_j\) lie in an interval of length \(L+7\). The Vandermonde determinant is unchanged by replacing monomial columns by monic Chebyshev columns. The degree-\(j\) monic Chebyshev polynomial on an interval of length \(L+7\) has sup norm \(2((L+7)/4)^j\) for \(j\ge1\); the constant column has sup norm 1. Hadamard's inequality now yields
\[
  \prod_{i<j}|z_j-z_i|
   \le 8^4\,2^7 \left(\frac{L+7}{4}\right)^{28}.
\]
Thus for some anchor \(b_i\), the logarithm \(S\) of \(\prod_{j}(1+|b_j-b_i|)\) satisfies
\[
 S\ \le\ \log 8+\frac74\log 2+
              7\log\!\left(\frac{L+7}{4}\right).
\]
Indeed, multiply all eight possible anchor products and use the square of the Vandermonde bound. This uses a translate chosen by geometry of the packet, not necessarily its first hit.

Put \(A=x_i^2\), \(d_j=b_j-b_i\), \(P=(A:q)\) and \(F=\prod_j(X+d_jY)\). The form is monic in \(X\) and squarefree, and \((A,q)=1\) by normalization. Its coefficient absolute sum is at most \(\prod_j(1+|d_j|)\), so \(h(F)\le S\). Each \(A+d_jq\) is a positive square, and \(\log(A+d_jq)\le h(P)+\log(1+|d_j|)\). The truncated prime count is therefore at most \(4h(P)+S/2\), even if some of the factors share primes.

## Numerical comparison

Write \(B(K)=\log 8+\frac74\log2+
7\log((21K^2/[8(K-7)]+7)/4)\). The stipulated inequality implies
\[
 \log q\le h(P) \le \frac{288+(288+1/2)B(K)}{9/5} .
\]
The right hand side is increasing for \(K\ge53\). At \(K=500\), the span bound is less than 1332 and therefore \(B(500)<7\log335+\frac{19}4\log 2<44\). This yields an upper bound less than 7218, whereas \(3135\log10>7218\). Thus there is no counterexample for \(K\le500\).

For \(K\ge500\), \(B'(K)\le7/K\) by differentiating \(K^2/(K-7)\), so the upper bound increases at rate less than \(8\). The weighted determinant lower bound starts at 7220 and increases at rate 8, ruling out all larger \(K\) as well.

For strictly rational decimal checks, \(\log335<5.815\) and \(\log2<0.69315\) follow by lower-bounding the exponential series through degrees 32 and 18, respectively. Bounding \(e^{2.3024}\) through degree 24, then bounding its tail geometrically with ratio \(2.3024/26\), gives \(\log10>2.3024\).

## Scope

The numerical moving-form target is weaker than requesting a smaller constant in the same normalization. The argument does not estimate the constant supplied by Theorem B, and does not imply the conjecture from the rational three-term \(abc\) bound alone. It uses the existing computer-assisted windows and makes no Lean claim.
