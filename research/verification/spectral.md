# Verifying the finite reduction

[Paper](../../preprint/strong-rudin/strong-rudin.pdf) · [TeX](../../preprint/strong-rudin/strong-rudin.tex) · [Lean](../../lean/StrongRudin/README.md)

## Reproduce

Use Python 3 with assertions enabled, GNU Make, a C++17 compiler with OpenMP and the GMP development libraries. From the root run

```sh
make -C research check-spectral-full THREADS=7
```

This runs the scalar checks and both C++ searches without an input cache. Each search must end with `excluded=1`. The run recorded at the base commit took **8 min 51.320 s** in total with seven threads. Timing is machine dependent. The verifier rebuilds its tables on each run.

## The finite lemma

For the proof it suffices to rule out the two windows below. In each one the first hit has offset zero, $0<q\le 2^{4000}$, $8\mid q$, $q\ne24$ and the progression is primitive. In addition each hit must pass the two-sided span test below.

| Requirement | $13\le K\le21$ | $22\le K\le248$ |
|---|---:|---:|
| Hits required | 13 | 21 |
| Bound on the $i$th offset, starting at 0 | 155 | $101i$ |
| Maximum span $L$ | 155 | 2020 |
| Height cap in bits | 4400 | 4274 |
| Primitive shapes checked initially | 257,382 | 190,143,347 |
| Shapes excluded initially | 93,292 | 48,500,956 |
| Retained positive offset triples | 375,103 of 608,685 | 1,211,185,034 of 1,371,695,140 |
| Recursive calls | 811,564 | 3,061,585,550 |
| Complete lists before deferred tests | 0 | 288 |
| Additional arithmetic tests, including repeats | 0 | 76,637 |
| Complete lists after all tests | 0 | 0 |

For $K\le21$, the first thirteen hits fit in $[0,t_{21}]$ and $t_{21}=155$. This uses the inclusive bound, so records are covered. There is no need to classify or reflect whole surviving lists. For larger $K$, maximize $n_j-101j$. The inequality $t_K<101(K-20)$ on $[22,248]$ ensures $j+20<K$ and the next twenty offsets are at most $101i$.

### Shape tests

Subtract the first index of each quartet, divide the remaining offsets by their gcd and reflect if necessary to obtain $0<b<c<d$ and $b+c\le d$. The [arithmetic verifier](quartet.hpp) uses the curve with roots $0,-b(d-c),-c(d-b)$ and point $T=(bc,bcd)$. All orientations and allowed dilations are covered by a single certified exclusion. Every inconclusive step keeps the shape.

Both columns use the same estimate. For $r$ hits of span at most $L$, summing the Gram matrix over the corresponding rows and columns gives a nonnegative sum of squares. The geometric mean of the pair distances divided by $\sqrt q$ is therefore at least $(q/4)^{-1/(2r-2)}$ and at most $L\sqrt q/x_{\max}$. Section 4 gives $x_{\max}^2\le L^2 q^{r/(r-1)}$. Hence the height in bits is at most $4\log_2 L+4000r/(r-1)$, within both caps.

Local conditions use the pairing in Section 6. Every sample with trivial product class is orthogonal to every admissible pair. A span of half the label dimension is therefore sufficient. Smaller spans impose no condition. The two bits encoding an odd unit are the two high bits of its residue modulo eight. Their xor is the second unit character in the paper.

The halving step stays in the class of $T$. Repetition in a finite height ball gives an odd multiple of the original point in $\mathbb Z T$. The torsion and divisor checks let us cancel every odd prime.

For the multiplier bound, the polynomial $R(t)$ in Section 6 has roots $x(U+V)$ and $x(U-V)$ away from the diagonal. On the diagonal it becomes the linear duplication polynomial. In both cases $R(-u)$ is a square. The resulting height inequalities have explicit constants $C_u,C_d$ and the second difference uses $C=C_d+C_u$. The integer comparison $m^2D_j\le 4^j(3H_0+C_u)$ is unchanged. The sentinel 256 retains the quartet. Only odd multipliers through 255 can enter the exclusion sieve.

Both windows use 32 primes above $2L$. For surviving odd multiples at most 17, dividing the exact slope by the dilation recovers $q$ and the anchor value $a_0$ as the absolute numerator and positive denominator. List the nearest square distances $L_i,R_j$ on the two sides, through radius 23,002, starting both lists at 0. Require some pair with $13\le k=i+j+1\le248$ and $8(L_i+R_j)\le3k^2-2k$. In an actual shortest counterexample the hits before and after the anchor give such a pair. [Anchor.lean](../../lean/StrongRudin/Anchor.lean) proves necessity of this test.

### Two stages

[rank_window.cpp](rank_window.cpp) precomputes a rejection bit only if $d\le1212$ or $b\le64$ in the normalized shape. Otherwise the bit stays zero. A row stores the allowed fourth offsets for a translated triple. Each appended position creates new triples. Their shifted rows restrict all future candidates. A prefix with fewer remaining candidates than missing positions can be dropped. Every real list would pass this procedure, since each of its quartets passes the arithmetic conditions.

A complete list in the larger window is checked for the deferred shapes until the first forbidden one. A deferred shape cannot occur with dilation at least two because $2\cdot1212>2020$. The program checks that the number of successful deferred exclusions equals the number of complete lists. The preliminary table alone is insufficient. One example that reaches the second stage is

```text
0 1 13 59 136 260 357 430 552 596 651 738 1140 1190 1267 1387 1541 1673 1688 1905 1921
```

The regression test rejects this list with the quartet $0,430,651,1921$ on its 39th arithmetic call. For the larger window, 190,219,984 calls suffice, compared with 571,136,508 in the previous full table. Initial shape counts are distinct. Deferred counts may repeat a shape. The previous table visited 1,830,225,475 prefixes. Deferring arithmetic reduces the number of shape tests but increases the number of recursive calls.

The Make target writes `research/.build/spectral-witnesses.txt` in lexicographic order. Each line has 21 offsets and four entries from that list witnessing a deferred exclusion. The [Lean data](../../lean/StrongRudin/Leaves.lean) store the same records and the normalized shapes. Run `python3 checks/verify_leaves.py` to compare every row with the full export if available, check the data and conditional closing lemma in Lean core, then replay just the chosen exclusions in C++. These 288 records use 157 distinct deferred shapes. This is a short check of the leaves only. It does not verify the completeness of the earlier search or its table.

### Lean replay

The [executable](../../lean/StrongRudin/Checker.lean) and [completeness proof](../../lean/StrongRudin/Search.lean) use ordinary lists. The search includes a membership and order check for a witness on each surviving leaf. Run `bash checks/replay_small.sh` to compile the same Lean functions with the pinned compiler and replay the **entire 13-hit window**. The [exporter](../../checks/export_small.cpp) independently rebuilds the local rejection table using the C++ arithmetic routines. No C++ enumeration of lists is used by this replay. The script took 32.811 seconds including compilation and table generation, of which 25.507 seconds were spent evaluating the Lean checker.

After building the Lean library, run `python3 checks/verify_search.py` for independent direct enumeration, cross-checks of packed rows and invalid witness tests. Run `python3 checks/verify_anchor.py` to compare the two-sided checks on 16 signed and dilated examples.

## Numerical bounds

[check_step.py](../notes/check_step.py) checks the sign constants in Section 4. For $K\ge249$ the full residue count rules out $s\le7$. If $K>8(s-1)$, among the last $8s-7$ roots some $s$ agree in the three heaviest columns. The two estimates for the geometric mean contradict each other. Hence $K\le8(s-1)$. The trace estimate then gives $s\ge K-4$ and the required rank for the determinant. These arguments are used only in the determinant range. The previous twenty intervals are no longer needed.

[check_spectral.py](../tests/check_spectral.py) checks the local constants, the branch and sign cases, the height caps and the scalar inequalities in Sections 2, 3 and 5. Both scripts enclose logarithms by extracting powers of two and using the positive series for $2\operatorname{atanh}((x-1)/(x+1))$ on $1\le x<2$ with a geometric tail bound. All comparisons use integers or rational numbers.

In each window of five hits the ten distances are grouped by the number of intervening gaps. Jensen's inequality saves $\log(2^{15}/9)>8.19$ in the mean of $\log V$. The constant in the five-hit estimate is at most $4.88$, so the constant after averaging is at most $4.88-0.38\cdot8.19<1.77$. This gives $3\log q<32\max(K,249)$.

For $K\ge249$ the trace inequality and three successive estimates give at least $K-5$ independent odd sign columns. With $b=x_0$, split the binomial expansion of $((b+x)+(b-x))^{11}$ into two halves at exponent six. Their difference is an odd polynomial of degree at most eleven. At a hit it is a combination of the six columns $x_i n_i^j$ and is congruent to the sign times $(2b)^{11}$ modulo the sixth power of the chosen prime power. This proves the odd divisibility of the determinant. At $K=249$ the first 238 odd primes have product greater than $2^{2108}$. The logarithm of the determinant would exceed $8931$ but be less than $8925$. The lower bound grows faster thereafter.

## Verification boundary

The Lean kernel checks the general search argument. The compiled small replay is a consistency check using an external table. The large search runs in C++. The actual tables, the arithmetic justifications of their rejection bits and the equalities for the two full searches are still required in Lean. The computations also do not prove the spectral input, its specialization, the determinant construction or the small-length classification. See the [remaining inputs](../../lean/StrongRudin/README.md#remaining-inputs).
