# Computation record for the strong and super-strong Rudin conjectures

[Preprint](../../preprint/strong-rudin/strong-rudin.pdf) · [Computational supplement](supplement.pdf) · [TeX](supplement.tex)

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

Here $h_2(X/Z)=\log_2\max(|X|,|Z|)$ in lowest terms. The [elliptic-curve argument in Section 2](supplement.pdf) applies with these parameters. For a translated, rescaled and possibly reflected quartet $0,b,c,d$ it tests the curve with roots $0,-b(d-c),-c(d-b)$. An arithmetic exclusion requires a proof that the point must be an odd multiple of $(bc,bcd)$, a height bound on the multiplier and the elimination of each candidate. An inconclusive test keeps the quartet. The arithmetic code is in [quartet.hpp](quartet.hpp).

For the first column the elementary height bound is $2B+6\beta(L)+4$ with $B=4000$, $L=156$ and $\beta(L)$ the bit length. For the second, the sign argument of Section 2 uses 21 hits of span at most $L$. Each sign separates at most $21^2/4$ pairs, giving $x_{\max}^2\le5L^2 q^{21/20}$. The resulting bound is $21B/20+6\beta(L)+8$ with $L=1800$. The code uses this sharper estimate only when its hit requirement holds.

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

For $22\le K<220$, the [prime-factor bound in Section 1](supplement.pdf) gives $\omega(q)\ge K-4$ for $q\ne24$. Since $8\mid q$, this implies $q\ge4\prod_{i=1}^{18}p_i>4\cdot10^{23}$. The span bound in that result includes the record boundary.

Choose $j$ maximizing $n_j-90j$. The inequality $t_K<90(K-20)$ gives $j<K-20$. The translated offsets satisfy $0=m_0<m_1<\cdots<m_{20}$ and $m_i\le90i$. The search starts with all $1\le m_1\le90$ and $m_1<m_2\le180$. No complete list survived. The reference run ended with

```text
k=21 span=1800 stride=90 excluded=1 nodes=728779596 depth=17
Verified step range from 400000000000000000000000 to 2^4000
```

## Numerical bounds

[check_step.py](../notes/check_step.py) replays the numerical part of the prime-factor theorem. [check_spectral.py](../tests/check_spectral.py) uses rational enclosures for logarithms and square roots. The logarithm is reduced to $[1,2)$, expanded as $2\operatorname{atanh}((x-1)/(x+1))$ through degree 43 and enclosed with a geometric tail estimate. Integer square roots are rounded up. Decimal printing occurs only after the inequalities have been checked.

The common weight $5c/7$ gives lower coefficients exceeding 0.710250 and 0.729269. The scalar checks also test the branch costs and sign configurations. The uniform statements about valuations come from the paper argument.

The transition at $K=220$ comes from the search. This is the first $K\ge22$ with $t_K\ge90(K-20)$. The upper estimate for $13\le K\le220$ is below $2565$, and thereafter its derivative is below two. Thus $W=\log q<2565+2\max(0,K-220)$.

For $K\ge220$, the primorial lower bound gives $W>1+5K$. Combining the two inequalities shows that $K<1000$ and $5<x=(W-1)/K<11.7$. [Section 3 of the supplement](supplement.pdf) uses nine initial columns and the cutoff $2400$. The prime integrals are below $2303$ and $94$. Monotonicity reduces all four coefficient checks to $K=220$, giving

$$
x\ge 13.8-\frac{21}{x}-\frac{9\sqrt{x}+8}{x^2}.
$$

Subtracting $x$ from the right side gives a concave function. The script checks positivity at both endpoints with $\sqrt{x}\le(x+9)/6$. Lean [checks the same contradiction](../../lean/StrongRudin/Gap.lean) from the normalized bound.

## Verification boundary

The computations do not verify the spectral theorem, the local height arguments, the proof of the elliptic-curve test or the published classification through length 52. The [Lean audit and plan](../../lean/StrongRudin/README.md) record exactly which implications Lean checks and which assumptions it retains.
