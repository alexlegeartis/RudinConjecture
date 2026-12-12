# Excluding an interval of common differences using elliptic curves

We consider a short block of square hits inside a primitive progression
$a+qn$, $q>0$, $(a,q)=1$, with $q$ odd or divisible by eight. No bound
on $a$ is needed. The test in this
note takes a span $L$, a target $r$ and an integer $B$. The step range is

$$
q_{\min}\le q\le 2^B.
\tag{1}
$$

The following arguments describe the certificate checked by
[`rank_window.cpp`](../verification/rank_window.cpp). A shape can always
be retained when a test is inconclusive. The verifier only discards a shape
after proving it cannot occur among $r$ hits in span $L$ with (1).

**Application to strong Rudin.** With the [published verification through
52](https://arxiv.org/abs/1301.5122) as finite input,
the calculation below excludes **any** counterexample whose original
step has absolute value at most $10^{1816}$. For a counterexample of
minimal length, its normalized step would have to satisfy both
$$
q>\left(5\left(\frac{15 K^2}{8(K-5)}\right)^4\right)^{150},
\qquad
q>K^{200} \exp(3000) .
$$
Here $K$ is the number of hits. These yield two conditional reductions
for **every** length in Section 7. The numerical hypotheses in that
section are unproved. The [full argument](strong-reductions.pdf) includes
the determinant bound used for $K\ge360$.

The three sets of parameters are as follows. Here $W$ bounds the offsets
in the combinatorial table and $L\ge W$ is used in the arithmetic tests.

| Target | $r$ | $W$ | $L$ | $q_{\min}$ | $B$ |
|---|---:|---:|---:|---:|---:|
| Early, 13 to 21 hits | 13 | 156 | 156 | 2 | 7500 |
| Large, used in the main result | 21 | 2880 | 6000 | $4\cdot10^{23}$ | 7500 |
| Smaller standalone test | 21 | 1800 | 1800 | $4\cdot10^{23}$ | 3200 |

## 1. Four indices and one elliptic curve

Take four distinct indices. After translation, dividing differences by
their gcd and possibly reflecting, their shape is $0,b,c,d$, with
$0<b<c<d\le L$ and $(b,c,d)=1$. We use either orientation by allowing
the original index at position $i$ to be $j+\eta h i$, where $\eta=\pm1$,
$h\ge1$ and $hd\le L$. Write $a_0=a+qj$, $t=\eta hq/a_0$. All hits are
nonzero since $(a,q)=1$ and $q>1$. Then $1+it$ is a nonzero rational
square at $i=b,c,d$.

Put $u=b(d-c)$, $v=c(d-b)$, so $0<u<v$, $v-u=d(c-b)$. Use

$$
 E:\ y^2=x(x+u)(x+v),\qquad T=(bc,bcd),\qquad x(P)=bc+bcd\,t.
$$

Indeed

$$
 (x(P),x(P)+u,x(P)+v)=(bc(1+dt),bd(1+ct),cd(1+bt)).
$$

Thus $P$ exists, and $P-T\in 2E(\mathbb Q)$ by full 2-descent.
We describe how to certify

$$
 P=[m]T\quad\text{for some odd }m.
\tag{2}
$$

### A 2-descent with local upper bounds

The full Kummer map to two squareclasses is
$\delta(P)=(x,x+u)$ away from the three roots, with $\delta(O)=(1,1)$.
At a root replace the zero entry of the three-factor list by the product
of the other two before dropping the third coordinate. This gives

$$
 (uv,u),\quad(-u,-u(v-u)),\quad(-v,u-v)
$$

at the points of order two. Its kernel is the subgroup of doubles, over
the rationals and over each completion. See the discussion of complete
2-descent in
[Silverman, *The Arithmetic of Elliptic Curves*, Chapter X](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf).

The two global classes are supported on the sign and the primes dividing
$2uv(v-u)$. At every other prime, a negative valuation of $x$ is even
and occurs in all three factors. For integral $x$ at most one factor can
have positive valuation, and that valuation has to be even. Thus if there
are $k$ generators, the global space lies in $\mathbb F_2^{2k}$.
The verifier requires the three torsion images and $(bc,bd)$ together
to span a space of dimension three. It then imposes the following linear
conditions.

* The signs of the first two factors agree. This follows from the real
  locus $x\ge0$ or $-v\le x\le-u$, including the torsion convention.
* At each listed prime $p$, the image over $\mathbb Q_p$ has dimension
  two for odd $p$ and three for $p=2$. In fact, a sufficiently small open
  subgroup of $E(\mathbb Q_p)$ is isomorphic to $\mathbb Z_p$. The exact
  sequence with finite quotient, under multiplication by $2$, gives
  $|E(\mathbb Q_p)/2E(\mathbb Q_p)|=4|2|_p^{-1}$ since all four
  2-torsion points are rational. Each local squareclass is recorded by
  the parity of the valuation and the quadratic character of the unit part
  for odd $p$, or the odd part modulo $8$ at $2$. In the latter case the
  two bits above the units bit are additive under multiplication of odd
  residues.
* The verifier starts with the known local images and samples a finite
  list of other $x$ values. It includes a sample only if the product
  $x(x+u)(x+v)$ is nonzero and a $p$-adic square. Once the known dimension
  is attained, this gives a basis of the local image. The condition on
  a global vector is that its localization reduce to zero modulo that
  basis. An incomplete local basis gives no constraint.

If the simultaneous nullspace has dimension three, the Mordell–Weil
rank is one, $T$ has odd free coefficient, and there is no rational point
of order four. A point of order four would make a nonzero point of order
two a double, contrary to the independence test. To exclude odd torsion
we require the gcd of the odd parts of $\#E(\mathbb F_p)$ to be one
for some odd primes of good reduction. All rational torsion injects at
these primes since the kernel of reduction is torsion-free. For example
on this model the formal inverse is $z\mapsto-z$ and the multiplication
series for $[p]$ on $p\mathbb Z_p$ is $pz+O(z^3)$. This increases a
nonzero parameter's valuation by exactly one. Multiplication by a unit
preserves the valuation.

### A finite saturation test with no prime cutoff

Suppose $T=[l]R$ for some odd prime $l$. We show that this implies a
second, very small configuration of four squares. Let the four positions
be $s_i\in\{0,b,c,d\}$ and write
$\Delta_i=\prod_{j\ne i}(s_j-s_i)$. Consider

$$
 Y^2=\prod_i(z+s_i).
$$

With the branch point at $-s_i$ as origin, a cubic model is

$$
 X_i=\frac{\Delta_i}{z+s_i},\quad
 Y_i=\frac{\Delta_i Y}{(z+s_i)^2},\qquad
 Y_i^2=\prod_{j\ne i}\left(X_i+\frac{\Delta_i}{s_j-s_i}\right).
$$

At $s_i=0$ the additional translation $x=X_i+bc$ gives $E$.
The point $T$ is the positive point at infinity on the quartic and
$X_i(T)=0$ on every cubic. A change of branch-point origin is translation
by a point of order two, so the odd multiplication map is the same on
all models. As $T$ has infinite order, $R$ is neither a branch point nor
a point above infinity, the latter two being $\pm T$. Each $X_i(R)$ is
integral. Otherwise $R$ would reduce to the identity at a finite prime
on that integral model, and $[l]R$ would also reduce to the identity.

Write $z(R)=A/Q$ in lowest terms with $A>0$. Here $z(R)\ne0$ and $Q\ne0$.
Since $\delta(R)=\delta(T)$, every $1+s_iQ/A$ is a rational square.
The integers $A+s_iQ$ thus have a common squarefree part which must be
one, by $(b,c,d)=1$ and $(A,Q)=1$. Integrality of
$X_i(R)=\Delta_i Q/(A+s_iQ)$ yields

$$
 0<A+s_iQ \mid |\Delta_i|,\qquad A+s_iQ\ \text{a square}.
\tag{3}
$$

If the largest square divisors at two indices are both at most their
distance, (3) is impossible. Otherwise one may loop over square divisors
at $0,d$, use their difference to find $Q$, and check the middle two
values. If (3) is impossible, $T$ is not divisible by any odd prime.
Because there is no odd torsion this forces its free coefficient to be
$\pm1$. Now $P-T\in2E(\mathbb Q)$ and the torsion is killed by two, so
(2) follows. We may choose $m>0$ by changing the sign of $P$, and $m=1$
is impossible since $t\ne0$.

## 2. A bound on the multiplier

All logarithms in this section are base two. Let
$H(x)=\max(|X|,|Z|)$ for a reduced fraction $x=X/Z$ and $h=\log_2 H$.
Write $\beta(n)=1+\lfloor\log_2 n\rfloor$ for positive integers.
Set $L_0=\beta(L)$. The difference of any two of the $r$ distinct
squares in the window is at most $qL$ in absolute value. Hence
$0<a_0\le(qL)^2$, by factoring the difference of two squares.
The expression for $x(P)$ in Section 1 gives

$$
 h(x(P))\le H_0=2B+6L_0+4 .
$$

For the larger calculation we use a sharper bound with $r=21$,
$B=7500$ and $L=6000$. If $8\mid q$ take $\delta=2$, $Q=q/4$.
Otherwise take $\delta=1$ and $Q$ the odd part of $q$.
At each odd prime power exactly dividing $Q$, all the roots have the
same value up to sign, since they are units and their squares agree.
When $2^e\parallel Q$, use signs modulo $2^{e+1}$. In this case the
roots are odd and their squares agree modulo $2^{e+2}$.

For positive roots $x_i<x_j$ let $d_{ij}$ be the product of the full
prime powers of $Q$ where their signs differ. Then
$\delta d_{ij}\mid x_i+x_j$ and
$\delta Q/d_{ij}\mid x_j-x_i$. Thus
$$
 x_i+x_j\le\frac{qL}{\delta Q}d_{ij}\le 4L d_{ij}.
$$
Each sign coordinate separates at most $r^2/4$ pairs, so the geometric
mean of $d_{ij}$ over all pairs is at most
$Q^{r/(2(r-1))}$. It follows that
$x_{\min}\le 2L q^{21/40}$ and
$x_{\max}^2\le x_{\min}^2+qL\le 5L^2 q^{21/20}$.
At $x(P)=bc+\eta h bcd q/a_0=X/Z$ we obtain
$\max(|X|,v|Z|)\le6L^4 q^{21/20}$. In this calculation take
$$
 H_0=21B/20+6L_0+8.
$$
This bounds $h(x(P))$ and even
$\log_2\max(|X|,v|Z|)+4/3$.

For brevity put $h(R)=h(x(R))$. We use the normalized canonical height
$\lambda(R)=\lim_{k\to\infty}4^{-k}h([2^k]R)$, which satisfies
$\lambda([m]R)=m^2\lambda(R)$ by the canonical height theorem
([Silverman, Chapter VIII](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf)).
On the real component $X,Z\ge0$ the duplication formula gives

$$
 (X,Z)\longmapsto
 ((X^2-uvZ^2)^2,\ 4XZ(X+uZ)(X+vZ)).
$$

For primitive input the gcd of the two entries divides their homogeneous
resultant $(4uv(v-u))^4$. This follows also by factoring the second
entry into four linear factors. Before reduction, the maximum entry is
at most $2^{C_u}H^4$, $C_u=4\beta(v+1)+4$, and at least $H^4/(4v)$.
For the lower bound use the first entry if $X\le Z$ (as $uv\ge2$)
or if $X^2\ge 2uvZ^2$. In the remaining case use
$4X^3Z\ge4X^4/\sqrt{2uv}$.
Consequently $-C_d\le h(2R)-4h(R)\le C_u$ with

$$
 C_d=4(2+\beta(u)+\beta(v)+\beta(v-u))+\beta(v)+2.
$$

Telescoping, for any computed $j$ with a positive lower bound we have

$$
 m^2\le
 \frac{(3H_0+C_u)4^j}{3(\beta(H(x([2^j]T)))-1)-C_d}.
\tag{4}
$$

This only uses integer arithmetic. The table covers odd multipliers
through 255. Before using it the verifier checks that (4) excludes
$m=257$ by strict integer comparison. If not, or if the verifier
obtains no bound, the rank-one test retains the shape.

## 3. Testing all remaining multiples and dilations

For fixed odd $m\ge3$ from (4) and $1\le h\le L/d$, every other hit at
index $j+\eta w$ satisfies $|w|\le L$ and

$$
 1+\frac{x([m]T)-bc}{h b c d}\,w\ \in\mathbb Q^2 .
\tag{5}
$$

Here $\mathbb Q^2$ denotes rational squares, including zero. Use only odd primes $p$ of good reduction for the displayed model
for which $hbcd$ is a unit. The smaller computation uses primes above
$2L$. The larger one starts above $149$ and explicitly skips primes
dividing $uv(v-u)hbcd$. The same residue may correspond to several
positions, which are counted separately. Reduce $[m]T$ in $E(\mathbb F_p)$ by repeated addition
of $[2]T$, starting at $T$. When the result is the identity ignore the
prime. Otherwise keep only those $w$ for which (5) holds in $\mathbb F_p$.
If fewer than $r$ positions survive, the pair $(m,h)$ is impossible.

For small remaining $m$ one further check uses the exact rational multiple:
the numerator of the reduced fraction
$(x([m]T)-bc)/(bcd)=\eta hq/a_0$ has absolute value at least $q$ because
$(a_0,q)=1$. A numerator below the lower endpoint in (1) therefore
eliminates this $m$ for every $h$. A quartet is forbidden only if **every**
pair $(m,h)$ has been eliminated.

## 4. A second test for curves of rank two

The larger calculation uses a second test on some quartets that survive
the first one. A progression with a small step supplies an auxiliary
rational point on $E$. Finding such a point can help exclude the same
four positions for an enormous step. All decisions about which auxiliary
points to try are optional. A failure at any of the following tests means
the quartet is retained by this test.

Use the actual four offsets $0,hb,hc,hd$ in either orientation, with
$(b,c,d)=1$. Denote the point of Section 1 associated to the unknown step
by $S$, so $S-T\in2E(\mathbb Q)$. Suppose for some positive integers
$z_0,z_1,z_2,z_3$ and $q_0\le6000$ we have

$$
(z_1^2,z_2^2,z_3^2)=(z_0^2+Qb,z_0^2+Qc,z_0^2+Qd),\qquad Q=hq_0.
$$

Put
$$
 P=\left(bc+\frac{bcdQ}{z_0^2},\frac{bcd\,z_1z_2z_3}{z_0^3}\right).
$$

Again $P-T=2U$ for some $U\in E(\mathbb Q)$. Repeat the independence
and odd torsion tests from Section 1. This time require that the nullspace
of the local constraints have dimension at most **four**, giving rank at
most two. We will certify

$$
 E(\mathbb Q)=\mathbb Z T\oplus\mathbb Z U\oplus E[2].
 \tag{6}
$$

### 4.1. Lower bounds in the height lattice

Use base-two logarithms for the height computations. For $x=X/Z$ in
lowest terms set $H_*(x)=\max(|X|,v|Z|)$ and $h_*=\log_2 H_*$.
This gives the same canonical height $\lambda$ as in Section 2 since
$0\le h_*-h\le\log_2 v$. At each prime $p$ let $a_p\ge b_p\ge c_p$
be the three valuations of $u,v,v-u$, arranged in decreasing order. Put

$$
 F=\prod_{a_p\ge2}p^{a_p+b_p},\qquad
 C=4+2\lceil\log_2(vF/u)\rceil .
$$

For every nontorsion double $R$ we have
$$
 -C\le h_*(2R)-4h_*(R)\le4 .
 \tag{7}
$$

Here is a proof. By 2-descent $X,Z,X+uZ,X+vZ$ are positive integer
squares. Indeed the three rational factors are nonzero squares, each
with denominator $Z$ in lowest terms, and we take $Z>0$. Write
$H=H_*(x(R))$. For the pair before cancellation in Section 2, the
maximum of the numerator and $v$ times the denominator lies between
$(u/v)^2 H^4/4$ and $16H^4$. For the lower bound, when $X\ge vZ$ use
the first entry for $X\ge2vZ$ and the second otherwise. When $X<vZ$
use the first entry for $X^2\le uvZ^2/2$. In the remaining case the
scaled second entry is at least $4v^2 X^2 Z^2>2(u/v)H^4$.

The gcd of the two **unscaled** entries divides $4F^2$. A prime
dividing $Z$ does not divide the numerator. Otherwise, write $r$ for
the largest of the valuations of $X,X+uZ,X+vZ$ and $s$ for the sum
of the other two. Comparing the factor of largest valuation with
the other two gives $s\le a_p+b_p$. If $s>0$ then at least two factors
are divisible by $p^2$, hence $a_p\ge2$. If $r\le s$, the denominator
has valuation $v_p(4)+r+s\le v_p(4)+2s$.
If $r>s$, replace $X$ in $X^2-uvZ^2$ by the nearest of $0,-uZ,-vZ$.
This changes the expression by a multiple of $p^r$. Its value at that
root is, up to sign, the product of the other two linear factors there,
with valuation exactly $s$. Thus the numerator has valuation $2s$,
even when $s=0$. These bounds prove the gcd claim and (7).

For every nontorsion point $R$, telescoping (7) from $2R$ gives

$$
 \lambda(R)\ge\mu:=\frac{3\lfloor\log_2 v\rfloor-C}{12}.
$$

We proceed only for $\mu>0$. For $R_1=T,R_2=P,R_3=P+T$ compute
$l_j=\lfloor h_*([8]R_j)\rfloor$. Use exact rational duplication
three times, failing the test if any required abscissa is infinite or
zero. These points are nontorsion since the torsion subgroup is $E[2]$.
For $P+T$ the slope in the addition law is
$(z_1z_2z_3-z_0^3)/(z_0 Q)$. Telescoping now gives
$$
 \frac{a_j}{192}\le\lambda(R_j)\le\frac{b_j}{192},\qquad
 a_j=3l_j-C,\quad b_j=3l_j+7.
$$

Let $c=\max(b_1+b_2-a_3,b_3-a_1-a_2)$ and
$D=4a_1a_2-c^2$. We require $a_1,a_2,D>0$. Since
$384|\langle T,P\rangle|\le c$ for the height pairing, its Gram
matrix on $T,P$ has positive determinant. Thus they are independent
and the rank is exactly two.

### 4.2. Proving saturation

Let $I$ be the index of the free images of $T,U$ in the full free
group. The determinant of the full height lattice is at least
$3\mu^2/4$. Indeed a shortest vector is primitive. Extend it to
a basis and subtract an integer multiple of it from the second vector
so the absolute scalar projection is at most half the first length.
The second length is at least the first. Squaring the area gives the
bound. The index for $T,P$ is $2I$. Comparison of determinants gives
$$
 3I^2\mu^2\le \lambda(T)\lambda(P)\le b_1 b_2/192^2 .
$$
We proceed only if the resulting integer upper bound is in $[1,31]$.

* If $2\mid I$, the free image of $U$ is congruent to either $0$ or
  $T$ modulo two, since that of $T$ is nonzero. As $E[2]$ is killed
  by two, one of $P-T,P+T$ then belongs to $4E(\mathbb Q)$. For
  each sign separately require a good prime with $8\mid N_p$,
  $N_p=\#E(\mathbb F_p)$, for which $[N_p/8](P\pm T)$ reduces to a
  nonidentity point. This rules out the respective divisibility since
  the exponent of $E(\mathbb F_p)$ divides $N_p/2$ by full 2-torsion.
* If an odd prime $l$ divides $I$, the free images of $T,P$ are
  dependent modulo $l$. Thus $T$ or some $P+jT$ with $0\le j<l$
  belongs to $lE(\mathbb Q)$, as multiplication by $l$ is invertible
  on the torsion. For each of these $l+1$ points, require a good prime
  with $l\mid N_p$ where multiplication by $N_p/l$ gives a nonidentity
  reduction. Do this for every odd prime up to the index bound.

When every test succeeds we have proved (6). In particular
$S=T+2R=mT+nP$ with $m+n$ odd, because $2U=P-T$.

### 4.3. Exhausting the possible points

The sharper height estimate from Section 2 gives $\lambda(S)\le H_0$.
In detail, for $x(S)>0$ the upper bound in (7) holds without any
square assumption on the four factors, and $h_*(S)+4/3\le H_0$.
Complete the square in the height quadratic form, using
$384|\langle T,P\rangle|\le c$. This gives
$$
 m^2 D\le4H_0\cdot192\,a_2,\qquad
 n^2 D\le4H_0\cdot192\,a_1.
$$
For example $192\lambda(S)\ge a_1m^2-c|mn|+a_2 n^2
\ge Dm^2/(4a_2)$. We require both integer bounds on absolute
coefficients to be below $120$. Negation allows $n>0$ or $n=0,m>0$.
$T$ has slope zero, and $P$ has slope $Q/z_0^2$ with reduced numerator
at most $Q\le6000^2$, below the lower endpoint in (1). Here the slope
of $R$ means $(x(R)-bc)/(bcd)$.

For every other admissible pair run the test (5) with $[m]T$ replaced
by $mT+nP$ and the actual dilation $h$. Require the prime also to be
coprime to $z_0$. An exclusion now forbids the actual four offsets and
their reflection. It gives no automatic exclusion for any other dilation.

The procedure for finding small auxiliary points in
[`rank_two.hpp`](../verification/rank_two.hpp) tries steps $q_0\le6000$
odd or divisible by eight. It collects up to 500 positive roots at most
50000 in each unit square class and samples quartets inside lists with
at least 30 positions in span 6000. The sample is deterministic. Every
one of the four auxiliary squares is verified by exact multiplication.

## 5. Checking the combinatorial implication

Normalize each quartet to $0,b,c,d$ with $\gcd(b,c,d)=1$, choosing the
orientation with $b+c\le d$. Translate the table back to a bit set for
each pair $0<i<j$. Its bit $k>j$ means the shape of $0,i,j,k$ has been
retained. A window is translated to have first hit zero. The search
enumerates the second and third positions, then extends in increasing order.
On adding $x$ to a prefix, the future candidate set is intersected with
the translated table for every triple $u<v<x$ with $u,v$ in the prefix.
Each step retains every possible completion.

In the early calculation the verifier searches all tuples starting at
zero and ending before $t_K$ for each $K=13,\ldots,21$. Here $t_K$ is the
zero-based index of the $K$th benchmark hit. A rank-one exclusion needing
only $r=13$ hits works for all these lengths.

The standalone test requires a specific additional property of the positions.
It checks that there is no tuple

$$
0=s_0<s_1<\cdots<s_{20},\qquad s_i\le90i,
\tag{8}
$$

all of whose quartets are retained for $L=1800$, $r=21$, $B=3200$.
In a prefix with $h$ positions, the candidate set must contain at least
$21-h$ positions and its next selected element must be at most $90h$.
These are the only extra pruning rules.

The larger calculation uses $144i$ in (8), the same $r=21$ and
$B=7500$. The table is built through $W=20\cdot144=2880$, and we
use $L=6000$ as an upper bound in the arithmetic tests. Rank-one
exclusions apply to all dilations in the table. The additional
rank-two exclusions apply to both orientations at the specified scale.
The search is identical once the table has been constructed.

### Reproduction

Run `make -C strong check-large` with a GNU C++17 compiler, OpenMP and
GMP including the C++ headers. Use `THREADS=8` or similar to set the
thread count. The table is built anew in memory. All inputs are small
integers in the source file. On success the program prints the complete
step interval. The table and search counts can be compared separately.

| Quantity | Early | Large |
|---|---:|---:|
| Primitive shapes up to reflection | 261,390 | 1,655,443,460 |
| Primitive shapes excluded by rank one | 91,391 | 396,941,051 |
| Translated quartets | 620,620 | 3,977,165,760 |
| Quartets retained after rank one | 398,602 | 3,006,917,786 |
| Auxiliary points tested | — | 47,940,827 |
| Successful rank-two tests | — | 8,512,634 |
| Quartets retained after both tests | — | 2,989,892,518 |
| Largest number of chosen positions reached before pruning | 6 | 16 |
| Complete tuples | 0 | 0 |

The early part can also be run on its own with `make -C strong check-early`.
The search visits 8,477, 17,439, 23,067, 45,199, 59,339, 112,491,
145,797, 270,477 and 351,790 prefixes for $K=13,\ldots,21$, respectively.
The large run visits 2,858,758,649 prefixes starting with the 31,032
choices for the first two positive offsets.

For comparison, `make -C strong check-window` runs the smaller standalone
calculation with rank one alone. Its counts are as follows.

| Quantity | Count |
|---|---:|
| Primitive shapes up to reflection | 404,069,021 |
| Shapes proved forbidden | 100,566,967 |
| Translated quartets retained, out of 970,380,600 | 723,573,542 |
| Recursive searches, counting every visited prefix | 755,884,314 |
| Largest number of chosen positions reached before pruning | 17 |

For the smaller parameters the global Kummer space has at most $2(2+6\cdot4)=52$ coordinates
because each gap has at most four distinct prime factors
($2\cdot3\cdot5\cdot7\cdot11>1800$).
All residues used in group arithmetic are at most $3L=5400$.
The loop over powers of a local prime $p$ has condition
$p^j\le vp^2$, so even the final update is bounded by $L^5<2^{63}$.
The largest value tested for being a square is at most $L^3$, checked by
integer bisection. The rational group law and the duplication height
bound use GMP. For the larger parameters at most five distinct primes divide any gap,
so $2(2+6\cdot5)=64$ bits suffice. The bit in position $63$ is stored
as an unsigned integer. The bounds $L^5=6000^5<2^{63}$ and
$16L^4<2^{63}$ cover the loop over prime powers and the samples used
in it. The partial product for $F$ is abandoned above $v^2$, so even
the final update is at most $L^5$. The auxiliary roots are at most
50000, and height calculations with rational inputs use GMP. The
integer estimates on heights after three doublings in Section 4 fit
comfortably in signed 64-bit arithmetic. Indeed $h_*$ of the three
starting points is below 200 by the displayed coordinates and the
addition slope, so the upper duplication bound gives $l_j<13000$.
Even $4(3\cdot13000+7)^2\cdot120^2<2^{63}$.
The cutoff on $m$, the selection of primes and incomplete
local sampling can only retain additional quartets.

## 6. From a packet to an arbitrary length

Assume a counterexample with original step $q_0$ and $K$ hits. The
[published result through 52](https://arxiv.org/abs/1301.5122)
gives $K\ge13$. Normalize as in the [step note](strong-rudin.tex).
The new progression is primitive, its step $q$ is odd or divisible by $8$,
and $q\le4|q_0|$. It keeps all the hits. Their indices are
$0=n_0<\cdots<n_{K-1}=M<t_K<3K^2/8$ after trimming. The case $q=1$
is impossible since $K\le1+\sqrt M$ would follow. The case $q=24$
is excluded by the benchmark gap calculation. For $13\le K\le21$
the early search now forces $q>2^{7500}$.

For $K\ge22$ the prime-factor theorem gives $\omega(q)\ge K-4$, and in fact

$$
 q\ge4P_K,\qquad P_K=\prod_{i=1}^{K-4}p_i
$$

for the increasing primes $p_i$. Indeed, if $8\mid q$ then $q/4$
has the same prime support. If $q$ is odd, even the smallest possible
product of $K-4$ odd primes is $P_K p_{K-3}/2>4P_K$.

For $22\le K<360$ we have

$$
 M<t_K\le 144(K-20).
$$

This follows by the two quadratic formulas for $t_K$, also checked in
[the scalar verifier](../tests/check_window.py).
Choose $j$ maximizing $n_j-144j$. This maximum is at least zero, so
$j<K-20$. Then $s_i=n_{j+i}-n_j$ satisfies $s_i\le144i$ by maximality.
Since $4P_{22}>4\cdot10^{23}$, the large calculation excludes $q\le2^{7500}$.

For $K\ge360$ use the determinant of nine root columns and $K-15$ sign
columns from [Section 2 of the full argument](strong-reductions.pdf).
Together the estimates give

$$
\begin{array}{ll}
13\le K<360 &\implies q>2^{7500},\\
K\ge360 &\implies \log q>4183+\frac{23}2(K-360).
\end{array}
\tag{9}
$$

In particular $|q_0|>10^{1816}$. For $U_K=15K^2/(8(K-5))$, (9) gives

$$
 (5 U_K^4)^{150}< q,\qquad K^{200} e^{3000+50\mathbf1_{K<20}}<q.
\tag{10}
$$

The [scalar verifier](../tests/check_window.py) checks (10) through $K=360$
with rational log bounds. Beyond this, the logs of the left sides increase
by at most $600/K$ per unit, whereas the lower bound in (9) increases by
$23/2$.

For a separate smaller verification, use the early and standalone
calculations. The same choice of $j$ with stride $90$ works for $22\le K<220$.
The primorial bound for $K\ge220$ then gives $|q_0|>10^{562}$ in all cases.

## 7. Two explicit sufficient hypotheses

Either of the following inequalities would prove the original equality for
every $N\ge6$. Each includes numerical constants that are additional
assumptions.

### A genus-two height bound

For a squarefree integral binary sextic $F$, let $H(F)$ be the largest
absolute coefficient. Let $H(X:Z)=\max(|X|,|Z|)$ for coprime integers.
Consider the numerical version
$$
 H(X:Z)\le(5H(F))^{150}\quad\text{when }F(X,Z)\text{ is a square}.
\tag{11}
$$
It suffices to assume (11) for sextics split into six distinct rational
linear factors. [Stoll, Conjecture 3](https://arxiv.org/abs/0902.4165)
asserts existence of constants in such a polynomial bound for genus two.
The specific inequality (11) does not follow just from their existence.

Choose six successive hits of smallest span $l$. Each successive gap
enters at most five of the $K-5$ spans, so $l\le 5M/(K-5)<U_K$.
Translate the first index to zero and denote the six positions by
$0,d_1,d_2,d_3,d_4,l$. Write $A>0$ for the square at the first one.
Take the binary sextic

$$
 F(X,Z)=XZ\prod_{i=1}^4((l-d_i)X+d_i Z).
$$

It is squarefree and $H(F)\le F(1,1)=l^4$.
Set $g=\gcd(A,A+ql)\mid l$, since $(A,q)=1$, and take
$X=A/g$, $Z=(A+ql)/g$. Then

$$
 F(X,Z)=\frac{l^4}{g^6}A(A+ql)\prod_{i=1}^4(A+q d_i)
$$

is an integer and a rational square, hence an integer square. Moreover
$H(X:Z)\ge q$. This contradicts (11) by (10).

### A bound for number-field abc

Take $h,r_F,d_F$ with the normalizations of the
[five-hit inequality](pivot-abc.md). Consider the bound

$$
 h(C)\le \frac65\big(r_F(C)+d_F\big)+75
\tag{12}
$$

for nonzero zero-sum triples in multiquadratic fields of degree at most
eight. The bounded-degree number-field $abc$ conjecture allows an
unspecified additive constant. The number $75$ in (12) is an extra
numerical requirement.

A least-length counterexample has odd roots by the class argument
in [the main proof](strong-reductions.pdf). Apply the five-hit inequality
at $\alpha=6/5$ with $C_\alpha=75$. It gives
$\log q<200\log K+3000+50\mathbf1_{K<20}$, contrary to (10).
