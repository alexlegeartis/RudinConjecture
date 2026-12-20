# Computation record for the strong and super-strong Rudin conjectures

[Preprint](../../preprint/strong-rudin/strong-rudin.pdf) · [TeX](../../preprint/strong-rudin/strong-rudin.tex)

These checks are part of a single computer-assisted reduction. All logarithms in the mathematical statements are natural. Heights passed to the elliptic-curve code are in bits.

## Replay from the repository root

Use Python 3 with assertions enabled, GNU Make, a C++17 compiler with OpenMP, and the GMP development libraries for C and C++. No tables are downloaded.

```sh
make -C research check-spectral-full THREADS=7
```

The three targets can also be run individually. `check-spectral` verifies scalar inequalities. `check-spectral-records` checks all nine inclusive windows. `check-spectral-window` checks the common 21-hit window. The original reference 21-hit window run took 60 minutes 38 seconds with eight threads. Two seven-thread runs of the full target on a different machine took 11 minutes 59.9 seconds and 11 minutes 39.9 seconds. They used the same C++ searches and the previous scalar comparisons. These timings measure the computation only. The window table alone takes about 523 MB in decimal units. The compiler must keep assertions enabled.

## What each search proves

Consider a primitive progression of positive step $q$ divisible by eight. A hit is the index of a square. The least failure of either conclusion has $K\ge13$ hits starting at zero and ending at or before the benchmark index $t_K$. In a failure of uniqueness the final index **may equal** $t_K$.

| Parameter | Inclusive records | 21-hit window |
|---|---:|---:|
| Number of hits required for an arithmetic exclusion | 13 | 21 |
| Largest offset and span used in the tests | 156 | 2020 |
| Lower limit on $q$ | 2 | $4\cdot10^{23}$ |
| Upper limit on $q$ | $2^{4000}$ | $2^{4000}$ |
| Upper bound on $h_2(x(P))$ in bits | 8052 | 4274 |
| Primitive shapes up to reflection | 261,390 | 571,136,508 |
| Shapes with an exclusion proved | 91,577 | 140,747,486 |
| Offset triples retained | 398,082 of 620,620 | 1,026,691,974 of 1,371,695,140 |
| Maximum bound on the multiplier | 256 | 256 |

Here $h_2(X/Z)=\log_2\max(|X|,|Z|)$ in lowest terms. The [elliptic-curve argument in Section 6](../../preprint/strong-rudin/strong-rudin.pdf) applies with these parameters. For a translated, rescaled and possibly reflected quartet $0,b,c,d$ it tests the curve with roots $0,-b(d-c),-c(d-b)$. An arithmetic exclusion requires a proof that the point must be an odd multiple of $(bc,bcd)$, a height bound on the multiplier and the elimination of each candidate. An inconclusive test keeps the quartet. The arithmetic code is in [quartet.hpp](quartet.hpp).

Both columns use the same estimate. For $r$ hits of span at most $L$, summing the Gram matrix over the corresponding rows and columns gives a nonnegative sum of squares. The geometric mean of the pair distances divided by $\sqrt q$ is therefore at least $(q/4)^{-1/(2r-2)}$ and at most $L\sqrt q/x_{\max}$. Section 4 gives $x_{\max}^2\le L^2 q^{r/(r-1)}$. Hence the height in bits is at most $4\log_2 L+4000r/(r-1)$, within both caps.

For the multiplier bound, the polynomial $R(t)$ in Section 6 has roots $x(U+V)$ and $x(U-V)$ away from the diagonal. On the diagonal it becomes the linear duplication polynomial. In both cases $R(-u)$ is a square. The resulting height inequalities have explicit constants $C_u,C_d$ and the second difference uses $C=C_d+C_u/2$. The numerical tests in the search are unchanged.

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

For $22\le K\le248$, the [prime-factor bound in Section 4](../../preprint/strong-rudin/strong-rudin.pdf) gives $\omega(q)\ge 18$ for $q\ne24$. Since $8\mid q$, this implies $q\ge4\prod_{i=1}^{18}p_i>4\cdot10^{23}$. The span bound in that result includes the record boundary.

Maximize $n_j-101j$. For $22\le K\le248$ convexity gives $t_K\le(3K^2-2K)/8<101(K-20)$ by evaluating at $22$ and $248$. Since $n_0=0$, the maximizer has $j<K-20$. The translated offsets satisfy $0=m_0<m_1<\cdots<m_{20}$ and $m_i\le101i$. The search starts with all $1\le m_1\le101$ and $m_1<m_2\le202$. No complete list survived. The reference run ended with

```text
k=21 span=2020 stride=101 excluded=1 nodes=1830225475 depth=17
Verified step range from 400000000000000000000000 to 2^4000
```

## Numerical bounds

[check_step.py](../notes/check_step.py) checks the constants for the spacing of the last roots and the estimates for the sign matrix in Section 4. The spacing of the last 17 roots rules out $s=\omega(q)\le4$. The three columns with the largest weights give at most eight patterns. For $k$ odd and $K>8(k-1)$ some $k$ of the final $8k-7$ roots agree in those columns. Taking $k=3$ rules out $s=5,6,7$. The largest odd $k\le s$ then gives $K\le8(s-1)$. This bound only uses the hypotheses on a normalized least failure with $K\ge22$.

If $s\le17$ it now suffices to consider $K\le128$. The variance comparison of Section 4 is concave in $1/K$, so only the endpoints of each interval are checked. The three rows below use lower bounds for the total weight or for the eight largest weights. The margins are for the squared inequality in the paper.

| $s$ | Range of $K$ | Lower bound used | Verified margin |
|---|---|---|---|
| 8 to 10 | 22 to 32 | $M\ge A_3$ | $>1$ |
| 11 to 17 | 22 to 32 | $P_8\ge L_8$ | $>2$ |
| 8 to 17 | 33 to $8(s-1)$ | $M\ge A_5$ | $>8$ |

This excludes $s\le17$ by 20 pairs of endpoint checks. The common 21-hit search **still covers $22\le K\le248$**. The smaller endpoint of 128 concerns the prime count alone. For $K\ge249$ the inequality $s\ge K/8$ and the variance bound imply $s\ge K-4$ by log-concavity.

[check_spectral.py](../tests/check_spectral.py) checks the local constants, the branch and sign cases, the height caps and the scalar inequalities in Sections 2, 3 and 5. Both scripts enclose logarithms by extracting powers of two and using the positive series for $2\operatorname{atanh}((x-1)/(x+1))$ on $1\le x<2$ with a geometric tail bound. All comparisons use integers or rational numbers.

In each window of five hits the ten distances are grouped by the number of intervening gaps. Jensen's inequality saves $\log(2^{15}/9)>8.19$ in the mean of $\log V$. The constant in the five-hit estimate is at most $4.88$, so the constant after averaging is at most $4.88-0.38\cdot8.19<1.77$. This gives $3\log q<32\max(K,249)$.

For $K\ge249$ the variance bound gives at least $K-5$ independent odd sign columns. With $b=x_0$, split the binomial expansion of $((b+x)+(b-x))^{11}$ into two halves at exponent six. Their difference is an odd polynomial of degree at most eleven. At a hit it is a combination of the six columns $x_i n_i^j$ and is congruent to the sign times $(2b)^{11}$ modulo the sixth power of the chosen prime power. This proves the odd divisibility of the determinant. At $K=249$ the first 238 odd primes have product greater than $2^{2108}$. The logarithm of the determinant would exceed $8931$ but be less than $8925$. The lower bound grows faster thereafter.

## Verification boundary

The computations do not verify the spectral theorem, the local height arguments, the proof of the elliptic-curve test or the published classification through length 52. The [Lean audit and plan](../../lean/StrongRudin/README.md) describe a partial formalization. The C++ searches still require a separate soundness and coverage proof in Lean.
