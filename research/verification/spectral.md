# Verifying the finite reduction

[Paper](../../preprint/strong-rudin/strong-rudin.pdf) · [TeX](../../preprint/strong-rudin/strong-rudin.tex) · [Lean](../../lean/StrongRudin/README.md)

## Reproduce

Use Python 3 with assertions enabled, GNU Make, a C++17 compiler with OpenMP and the GMP development libraries. From the root run

```sh
make -C research check-spectral-full THREADS=7
```

This runs the scalar checks and both C++ searches without an input cache. Each search must end with `excluded=1`. The full command previously took **8 min 4.453 s** on seven threads before the short masks were added. The large window uses the same conditions. Only the small calculation has been rerun for this revision.

## The finite lemma

For a shortest counterexample let $K$ be the number of hits. Both tables require $8\mid q$, $q>0$, $q\ne24$ and a primitive progression. The small table covers $5\le K\le21$. It uses the following four masks and the nine-hit search.

| Hits $K$ | Maximum span $t_K$ | C++ recursive calls | Greatest depth | Complete lists |
|---|---:|---:|---:|---:|
| 5 | 7 | 16 | 4 | 0 |
| 6 | 12 | 46 | 4 | 0 |
| 7 | 15 | 70 | 4 | 0 |
| 8 | 22 | 202 | 4 | 0 |

For $9\le K\le12$, a proper block of $k\ge5$ hits has span greater than $t_k$ by the lower records. Hence $n_i<t_K-t_{K-i}\le12i$ for $1\le i\le8$ when $K-i\ge5$. Otherwise $n_i\le51<12i$. Thus the first nine hits qualify directly. [`Candidate.nine_prefix`](../../lean/StrongRudin/RecordBlocks.lean) proves this in Lean.

| Requirement | $9\le K\le21$ | $22\le K\le248$ |
|---|---:|---:|
| Hits required $r$ | 9 | 21 |
| Bound on offset $m_i$ | $12i$ | $101i$ |
| Maximum span $L$ | 96 | 2020 |
| Height cap in bits | 4600 | 4274 |
| Primitive shapes checked | 60,673 | 190,143,416 |
| Shapes excluded | 24,787 | 48,501,025 |
| Retained positive offset triples | 80,676 of 142,880 | 1,211,184,896 of 1,371,695,140 |
| C++ recursive calls | 4,505 | 2,061,242,830 |
| Greatest depth reached | 7 | 20 |
| Complete lists | 0 | 0 |

For $K\ge13$ the two windows follow from the same estimate. Before hit $j$ there are $n_j-j$ misses. This is at most $t_K-(K-1)$, strictly less than $(s-1)(K-r+1)$ for the respective slopes $s=12,101$. The quadratic upper bound for $t_K$ is convex, so testing the two endpoints in each range suffices. The maximizer of $n_j-sj$ has $j\le K-r$ and gives $m_i=n_{j+i}-n_j\le si$. Counting misses matters at $K=20$, where $t_{20}=145>12(20-8)$ but $145-19<11(20-8)$.

### Shape tests

Subtract the first index of each quartet, divide the remaining offsets by their gcd and reflect if necessary to obtain $0<b<c<d$ and $b+c\le d$. The [arithmetic verifier](quartet.hpp) uses the curve with roots $0,-b(d-c),-c(d-b)$ and point $T=(bc,bcd)$. All orientations and allowed dilations are tested for each proposed exclusion. Every inconclusive step keeps the shape.

Both columns use the same estimate. For $r$ hits of span at most $L$, summing the Gram matrix over the corresponding rows and columns gives a nonnegative sum of squares. The geometric mean of the pair distances divided by $\sqrt q$ is therefore at least $(q/4)^{-1/(2r-2)}$ and at most $L\sqrt q/x_{\max}$. Section 4 gives $x_{\max}^2\le L^2 q^{r/(r-1)}$. Hence the height in bits is at most $4\log_2 L+4000r/(r-1)$, within both caps for $r\ge9$. For $5\le K\le12$ the first five hits have span at most 51, giving $q\le2^{3600}$. Even at $r=5$ the bound is at most $4\log_2(96)+3600\cdot5/4<4600$.

Local conditions use the pairing in Section 6. Every sample with trivial product class is orthogonal to every admissible pair. A span of half the label dimension is therefore sufficient. Smaller spans impose no condition. The two bits encoding an odd unit are the two high bits of its residue modulo eight. Their xor is the second unit character in the paper.

The halving step stays in the class of $T$. Repetition in a finite height ball gives an odd multiple of the original point in $\mathbb Z T$. The torsion and divisor checks let us cancel every odd prime.

For the multiplier bound, the polynomial $R(t)$ in Section 6 has roots $x(U+V)$ and $x(U-V)$ away from the diagonal. On the diagonal it becomes the linear duplication polynomial. In both cases $R(-u)$ is a square. The resulting height inequalities have explicit constants $C_u,C_d$ and the second difference uses $C=C_d+C_u$. The integer comparison $m^2D_j\le 4^j(3H_0+C_u)$ is unchanged. The sentinel 256 retains the quartet. Only odd multipliers through 255 can enter the exclusion sieve.

The same polynomial gives the coordinates used in the sieve. Write $x_j=X/Z$ and $x_{j+1}=X'/Z'$. The two roots of $R$ are $bc$ and $x_{2j+1}$, so

$$x_{2j+1}=\frac{(XX'-uvZZ')^2}{bc(XZ'-X'Z)^2}.$$

Start with $(bc,1)$ and use the diagonal formula for even indices. Keeping the pairs unreduced makes each step polynomial, so it commutes with reduction modulo $p$. When the slope denominator vanishes modulo $p$, keep every offset for that test. [Abscissa.lean](../../lean/StrongRudin/Abscissa.lean) and [Sieve.lean](../../lean/StrongRudin/Sieve.lean) prove the rule under explicit curve and slope hypotheses. Run `make -C research check-abscissae` to compare with point addition and check the prefix bound below.

Both tables use 32 primes above $2L$. Retain a slope if at least five offsets survive for the small table, or 21 for the large one. For surviving odd multiples at most 17, dividing the exact slope by the dilation recovers $q$ and the anchor value $a_0$ as the absolute numerator and positive denominator. List the nearest square distances $L_i,R_j$ on the two sides, through radius 23,002, starting both lists at 0. Require some pair with $13\le k=i+j+1\le248$ and $8(L_i+R_j)\le3k^2-2k$. The small table additionally allows $5\le k\le12$ with $L_i+R_j\le t_k$. For odd $k$ this uses $8t_k=3k^2-4k+1$. At $k=5$ the span is seven. The five hits of $1+120n$ at $0,1,3,7,8$ illustrate why the exact bound matters. In an actual counterexample the hits on the two sides give such a pair. [Anchor.lean](../../lean/StrongRudin/Anchor.lean) verifies the $k\ge13$ condition. Its record counterpart remains part of the arithmetic proof.

### One search rule

[The verifier](rank_window.cpp) builds rows of allowed fourth offsets for each translated triple. It tests all primitive shapes up to reflection with $d\le1212$ or $b\le64$. In the larger window it also tests 69 explicitly listed shapes. These were selected by repeatedly choosing a shape excluding the most uncovered lists among the previous 288. Every one passes the same arithmetic check before its bit can be cleared. All other shapes remain allowed. The current verifier is independent of the previous lists.

Starting at zero, intersect the allowed offsets with the translated row for each new triple. Before choosing $m_h$, place the remaining hits from right to left. For each $i>h$ take the largest allowed offset at most $si$ (or $t_K$ for the four short masks) and strictly below its successor, if any. If there is no such offset the branch is empty. By reverse induction each reserved position is at least as far right as in every feasible continuation. Try all allowed $m_h\le sh$ below the first reservation, then recompute the bound in each branch. The reservations only bound the next choice. Each search ends before reaching its target depth.

### Lean replay

After setting up the [Lean library](../../lean/StrongRudin/README.md), run `bash checks/replay_small.sh`. The [exporter](../../checks/export_small.cpp) uses the C++ arithmetic alone. [The generator](../../checks/small.py) expands the normalized table and presents the rows as integers. [The search](../../lean/StrongRudin/Checker.lean) clears selected bits and intersects translated rows. The kernel checks the four short masks and the 9-hit Boolean equality in 12 branches. `Search.joint_certificate` still takes `Arithmetic 8 12 table` and `RecordBlock.Arithmetic table` as hypotheses. The large table needs both the arithmetic proof and the kernel evaluation.

Run `python3 checks/verify_search.py` to compare 252 small searches with direct enumeration and 144 boundary cases with C++ as well. Run `python3 checks/verify_anchor.py` for 17 signed and dilated cases. It compares the Python scan with both C++ modes and with Lean for $k\ge13$.

## Numerical bounds

[check_step.py](../notes/check_step.py) checks the sign constants in Section 4. For $K\ge249$ the full residue count rules out $s\le7$. If $K>8(s-1)$, among the last $8s-7$ roots some $s$ agree in the three heaviest columns. The two estimates for the geometric mean contradict each other. Hence $K\le8(s-1)$. The trace estimate then gives $s\ge K-4$ and the required rank for the determinant. These arguments are used only in the determinant range. The previous twenty intervals are no longer needed.

[check_spectral.py](../tests/check_spectral.py) checks the local constants, the branch and sign cases, the height caps and the scalar inequalities in Sections 2, 3 and 5. Both scripts enclose logarithms by extracting powers of two and using the positive series for $2\operatorname{atanh}((x-1)/(x+1))$ on $1\le x<2$ with a geometric tail bound. All comparisons use integers or rational numbers.

With the largest root as pivot, the ten distances and the four pivot distances save $\log(2^{15}/9)>8.19$ and $\log(32/3)>2.367$ respectively. Also $32\mid V$. Thus the mean of (7) is bounded by $4.292\log U+2.388$, with $U=3K^2/(2(K-4))$. At $U=380$ this is less than $27.884<27.888$. The tangent bound gives $3\log q<32\max(K,249)$.

For $K\ge249$ the trace inequality and three successive estimates give at least $K-5$ independent odd sign columns. With $b=x_0$, split the binomial expansion of $((b+x)+(b-x))^{11}$ into two halves at exponent six. Their difference is an odd polynomial of degree at most eleven. At a hit it is a combination of the six columns $x_i n_i^j$ and is congruent to the sign times $(2b)^{11}$ modulo the sixth power of the chosen prime power. This proves the odd divisibility of the determinant. At $K=249$ the first 238 odd primes have product greater than $2^{2108}$. The logarithm of the determinant would exceed $8931$ but be less than $8925$. The lower bound grows faster thereafter.

## Verification boundary

The Lean kernel checks the general search argument and the short-mask and nine-hit results on the same table. [`SmallCertificate.records`](../../lean/StrongRudin/PivotAverages.lean) then reduces the eight records to that certificate and the [three open local inequalities](../../lean/StrongRudin/CROSSWALK.md#the-three-open-local-inequalities). The [determinant proof](../../lean/StrongRudin/ThreeColumn.lean) and [averaging over all $K-4$ windows](../../lean/StrongRudin/PivotAverages.lean) are checked. See the [remaining inputs](../../lean/StrongRudin/README.md#remaining-inputs).
