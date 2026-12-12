# An extension of the restricted theorem

**Computer-assisted corollary.** For every integer $N\ge6$,
$$
  \max_{\substack{a,q_0\in\mathbb Z\\ 0<|q_0|\le 2^{7498}}}
                         Q(N;q_0,a)=Q(N;24,1).
$$
In particular this covers $0<|q_0|\le 10^{2257}$. There is no restriction
on the starting integer, and zero counts as a square.

This is an optional extension of [Theorem 1](strong-reductions.pdf)
using the same [verifier](../verification/rank_window.cpp) with a larger
table. All the arithmetic parameters in [the computation note](rank-window.md)
stay unchanged. The extra computation covers a wider interval of hit counts.

## Proof

Use the notation of the theorem. A counterexample with $K$ hits yields
a primitive progression with step $q$ odd or divisible by eight and
$$
 K\ge13,\qquad 0<q\le 4|q_0|,\qquad
 0=n_0<n_1<\cdots<n_{K-1}<t_K.
$$
For $13\le K\le21$ the early calculation gives $q>2^{7500}$.
For $22\le K<430$, the normalized step is at least $4\cdot10^{23}$ by
the prime-factor theorem and $t_K\le169(K-20)$ by the benchmark formula.
Choose $j$ maximizing $n_j-169j$. The maximum is nonnegative, so
$j<K-20$. Consequently $s_i=n_{j+i}-n_j$ gives a packet
$$
           0=s_0<s_1<\cdots<s_{20},\qquad s_i\le169i.
$$
The computation below excludes every such packet with $q\le 2^{7500}$.

For $K\ge430$, take $d=9$ in the determinant bound in Section 2 of
[the proof](strong-reductions.pdf). At $K=430$ it gives
$$
 \log q\ \ge\ \frac{429}{430}
 \left(2\sum_{j=2}^{416}\log p_j
        -\frac{430}{9}\log430-10\log(3\cdot430^2/8)\right)>5226.
$$
The determinant lower bound increases by more than $23/2$ per unit
of $K$ as proved there. Since $5226>7500\log 2$, we have $q>2^{7500}$
for every $K$. Dividing by four proves the corollary because step 24
is included in the maximum.

## Reproduction

Run `make -C strong check-wide THREADS=8` from the repository root.
This runs the early check again and rebuilds the larger table.
The same proof of completeness and integer bounds applies because
$W=20\cdot169=3380$ is still at most $L=6000$. For reference,
one run with Clang 16, OpenMP, GMP and 12 threads gave the following
counts.

| Quantity | Wider calculation |
|---|---:|
| Primitive shapes up to reflection | 2,676,345,904 |
| Shapes excluded by rank one | 634,674,231 |
| Translated quartets | 6,430,034,260 |
| Translated quartets retained after rank one | 4,880,597,904 |
| Auxiliary points tested | 56,607,101 |
| Successful rank-two tests | 10,245,671 |
| Translated quartets retained after both tests | 4,860,106,562 |
| Starting pairs | 42,757 |
| Prefixes visited, starting with the pairs and zero | 8,225,514,442 |
| Greatest number of positions reached | 17 |
| Complete tuples | 0 |

The [scalar verifier](../tests/check_window.py) checks the prefix thresholds,
the determinant at 430, the strict comparison $2^{7498}>10^{2257}$ and
the two optional height comparisons below.

## Effect on the conditional reductions

The following numerical hypotheses are **unproved**. They are unnecessary
for the corollary. The larger calculation lets us replace $75$ by $100$
in the first hypothesis of [Theorem 2](strong-reductions.pdf), and
$150$ by $180$ in the second. Either modified hypothesis suffices for
the unrestricted problem.

Indeed, the proposed split genus-two bound would give
$$
 \log q< 180\left(\log 5+4\log\frac{15K^2}{8(K-5)}\right).
$$
For the number-field hypothesis, the same five-hit argument gives
$\log q<200\log K+4050$ when $K<80$. For $K\ge80$ the chosen five hits
have span $L<3K^2/(2(K-5))\le 8K/5$, hence their Vandermonde product
satisfies
$$
 V\le\frac{3\sqrt{21}}{38416}L^{10}<\frac1{24}K^{10}.
$$
Thus the upper bound is
$\log q<4000+20\log(2V)<200\log K+3951$.
All the claimed comparisons through $K=430$ hold by the scalar check.
The upper bounds grow at rates at most $720/K$ and $200/K$ thereafter,
both smaller than the determinant increment.
