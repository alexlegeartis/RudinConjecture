# Computation record for the strong and super-strong Rudin conjectures

[Preprint](../../preprint/strong-rudin/strong-rudin.pdf) · [TeX](../../preprint/strong-rudin/strong-rudin.tex)

These checks are part of a single computer-assisted reduction. All logarithms in the mathematical statements are natural. Heights passed to the elliptic-curve code are in bits.

## Replay from the repository root

Use Python 3 with assertions enabled, GNU Make, a C++17 compiler with OpenMP, and the GMP development libraries for C and C++. No tables are downloaded.

```sh
make -C research check-spectral-full THREADS=7
```

The three targets can also be run individually. `check-spectral` verifies scalar inequalities. `check-spectral-records` checks all nine inclusive windows. `check-spectral-window` checks the common 21-hit window. The last run took about 29 minutes with seven threads in the reference environment. The row table alone takes about 377 MB in decimal units. The compiler must keep assertions enabled.

## What each search proves

Consider a primitive progression of positive step $q$ divisible by eight. A hit is the index of a square. The least failure of either conclusion has $K\ge13$ hits starting at zero and ending at or before the benchmark index $t_K$. In a failure of uniqueness the final index **may equal** $t_K$.

| Parameter | Inclusive records | 21-hit window |
|---|---:|---:|
| Number of hits required for an arithmetic exclusion | 13 | 21 |
| Largest offset and span used in the tests | 156 | 1800 |
| Lower limit on $q$ | 2 | $4\cdot10^{23}$ |
| Upper limit on $q$ | $2^{4000}$ | $2^{4000}$ |
| Upper bound on $h_2(x(P))$ in bits | 8052 | 4274 |
| Primitive shapes up to reflection | 261,390 | 404,069,021 |
| Shapes with an exclusion proved | 91,577 | 100,570,264 |
| Offset triples retained | 398,082 of 620,620 | 723,557,860 of 970,380,600 |
| Maximum bound on the multiplier | 256 | 256 |

Here $h_2(X/Z)=\log_2\max(|X|,|Z|)$ in lowest terms. The [elliptic-curve argument in Section 6](../../preprint/strong-rudin/strong-rudin.pdf) applies with these parameters. For a translated, rescaled and possibly reflected quartet $0,b,c,d$ it tests the curve with roots $0,-b(d-c),-c(d-b)$. An arithmetic exclusion requires a proof that the point must be an odd multiple of $(bc,bcd)$, a height bound on the multiplier and the elimination of each candidate. An inconclusive test keeps the quartet. The arithmetic code is in [quartet.hpp](quartet.hpp).

Both columns use the same estimate. For $r$ hits of span at most $L$, each sign separates at most $r^2/4$ pairs. Section 4 gives $x_{\max}^2\le L^2 q^{r/(r-1)}$. Hence the height in bits is at most $1+4\log_2 L+4000r/(r-1)$, within both caps.

[rank_window.cpp](rank_window.cpp) stores the retained final offsets of each translated triple in a bit set. Appending a position intersects the possible continuations with the row for every newly formed triple. Thus an extension can be lost only if it contains an excluded quartet, exceeds the prefix bounds or cannot reach the target size.

### Inclusive records

The initial set of positive offsets is $[1,t_K]$. At a complete list, the verifier checks **every** position against the benchmark and its reflection and continues the search. It fails on any other list or an incorrect final multiplicity.

| $K$ | $t_K$ | Nodes | Forward | Reflected |
|---:|---:|---:|---:|---:|
| 13 | 57 | 9143 | 1 | 1 |
| 14 | 70 | 18512 | 1 | 1 |
| 15 | 77 | 24432 | 1 | 1 |
| 16 | 92 | 47324 | 1 | 1 |
| 17 | 100 | 61730 | 1 | 1 |
| 18 | 117 | 116836 | 1 | 1 |
| 19 | 126 | 150808 | 1 | 1 |
| 20 | 145 | 280456 | 1 | 1 |
| 21 | 155 | 363372 | 1 | 1 |

The first five benchmark positions are $0,1,2,5,7$. The reflected list places them in the last eight terms. Either gives five hits in a length-eight progression of the same step. Its gcd stays one under translation, so [González-Jiménez and Xarles, Theorem 1](https://arxiv.org/abs/1301.5122) forces $q=24$. The survival of a position list alone makes no assertion about its realizability.

### Common 21-hit window

For $22\le K<220$, the [prime-factor bound in Section 4](../../preprint/strong-rudin/strong-rudin.pdf) gives $\omega(q)\ge K-4$ for $q\ne24$. Since $8\mid q$, this implies $q\ge4\prod_{i=1}^{18}p_i>4\cdot10^{23}$. The span bound in that result includes the record boundary.

Choose $j$ maximizing $n_j-90j$. The inequality $t_K<90(K-20)$ gives $j<K-20$. The translated offsets satisfy $0=m_0<m_1<\cdots<m_{20}$ and $m_i\le90i$. The search starts with all $1\le m_1\le90$ and $m_1<m_2\le180$. No complete list survived. The reference run ended with

```text
k=21 span=1800 stride=90 excluded=1 nodes=728779596 depth=17
Verified step range from 400000000000000000000000 to 2^4000
```

## Numerical bounds

[check_step.py](../notes/check_step.py) verifies the small periods and the sign matrix estimates in Section 4. For $22\le K<9216$ the primorial, the minimum of a convex function of one variable and the averaged projection inequality exclude 42,201,363, 12,463 and 99,334 pairs $(K,s)$ respectively. Both projections use the same number of classes. Their span bounds have product at most $2qY$, independent of the starting term.

[check_spectral.py](../tests/check_spectral.py) checks the local constants, the branch and sign cases, the height caps and the scalar inequalities in Sections 2, 3 and 5. Both scripts enclose logarithms by extracting powers of two and using the positive series for $2\operatorname{atanh}((x-1)/(x+1))$ on $1\le x<2$ with a geometric tail bound. All comparisons use integers or rational numbers.

In each window of five hits the ten distances are grouped by the number of intervening gaps. Jensen's inequality saves $\log(2^{15}/9)>8$ in the mean of $\log V$. This gives $\log q<2150+2K$. The first $K\ge22$ with $t_K\ge90(K-20)$ is $220$. The prefix search therefore applies up to $K=219$.

For $K\ge220$ the primorial gives $\log q>1+5K$, so $K<720$ and $5<x=(\log q-1)/K<11.8$. One trace estimate uses two sums over odd primes through 2500. The first sum is below $2390$ and the squared Frobenius bound is below $35^2$. For every integer $220\le K<720$, direct substitution gives $a_K>14$ and $b_K<25$. The determinant would require $(x-7)^2\ge24$, which is impossible on this interval.

## Verification boundary

The computations do not verify the spectral theorem, the local height arguments, the proof of the elliptic-curve test or the published classification through length 52. The [Lean audit and plan](../../lean/StrongRudin/README.md) record exactly which implications Lean checks and which assumptions it retains.
