# A five-hit inequality over multiquadratic fields of degree at most eight

The local estimate below is unconditional. It turns any five positive square
terms into eight $abc$ triples, counted with multiplicity. Forcing a square
term into the denominator gives fourth powers at the primes of that square's
root. The degree of the field and the exponent needed in $abc$ are independent
of the five indices.

## Result

Suppose $q>0$, $(a,q)=1$, and $x_i^2=a+qn_i$ with $x_i>0$ odd for five
distinct integers $n_i$. Set

$$
V=\prod_{i<j}|n_i-n_j|,\qquad B_j=\prod_{i\ne j}|n_i-n_j|.
$$

For a number field $F$, write $d_F=\log|\operatorname{disc} F|/[F:\mathbb Q]$.
For a nonzero triple $C=(C_1,C_2,C_3)$ in $F$ with no zero entries and
$C_1+C_2+C_3=0$, let $h(C)$ be absolute logarithmic projective height and
let $r_F(C)$ be the sum of $\log N\mathfrak p/[F:\mathbb Q]$ over finite
primes where the three valuations are not all equal. Put

$$
\mathcal D_\alpha(C,F)=h(C)-\alpha(r_F(C)+d_F).
$$

**Five-hit inequality.** For any pivot $j$ and $1\le\alpha<4/3$, the eight
triples constructed below in one multiquadratic field of degree at most eight
satisfy

$$
\boxed{\displaystyle
\mathbb E\,\mathcal D_\alpha(C,F)\ \ge\
\frac{4-3\alpha}{8}\log x_j
-\frac{\alpha-1/3}{2}\log V
-\frac16\log B_j-\frac12\log2 .}
\tag{1}
$$

**Application.** Let $C_\alpha\ge0$ be a uniform upper bound for
$\mathcal D_\alpha$ on the triples in these fields. For $1<\alpha<4/3$
the existence of such a constant follows from the bounded-degree number-field
[$abc$ conjecture](https://swc-math.github.io/aws/1998/98Vojta.pdf#page=6), with its discriminant
term. For any minimal counterexample to strong Rudin beyond the
[companion verification through length 157](../ARCHIVE.md#finite-input-and-related-work), the number $K$
of hits and the normalized step $q$ satisfy

$$
\boxed{\displaystyle
\log(4P_K)\le\log q<
\frac{16}{4-3\alpha}\big((5\alpha-1)\log K+C_\alpha\big),\qquad
P_K=\prod_{i=1}^{K-4}p_i .}
\tag{2}
$$

For example $\alpha=7/6$ gives $\log q<(464/3)\log K+32 C_{7/6}$.
This proves eventual equality under one fixed exponent of number-field
$abc$ without a determinant growth estimate. The constant matters for
the all-length question. Even setting $C_{7/6}=0$ in (2) leaves small
$K$ unresolved.

## Construction

Relabel the pivot as $5$. Put $b=x_5$, $D_i=n_5-n_i$ for $1\le i\le4$,
and choose square roots of the possibly negative $D_i$. Use the field

$$
F=\mathbb Q\left(\sqrt{D_4/D_i}:1\le i\le3\right).
$$

Let $Y_i=x_i/\sqrt{D_i}$, so $Y_i^2=b^2/D_i-q$. Choose independent signs
for $Z_i=\pm Y_i$, modulo simultaneous negation, and write $ij=Z_i-Z_j$.
The three entries

$$
C=\big((12)(34),\;-(13)(24),\;(14)(23)\big)
$$

sum to zero and belong to $F$ since $\sqrt{D_4}Z_i\in F$. They are nonzero
since the $Y_i^2$ are distinct. Expectations are uniform over the eight
choices. The new denominator is visible in the identity

$$
(Y_i-Y_k)(Y_i+Y_k)=b^2\frac{D_k-D_i}{D_iD_k}.
\tag{3}
$$

## Local bookkeeping

Fix a rational prime $p$. Use an extension of $v_p$ with $v_p(p)=1$. Write
$w=(v_p(C_\nu))_{\nu=1}^3$, $e$ for the ramification index in $F$, and
$d_p=v_p(\operatorname{disc}F)/[F:\mathbb Q]$. Define

$$
H(w)=\tfrac13\sum w_\nu-\min w_\nu,\qquad
I(w)=\mathbf 1_{\{w_\nu\text{ not all equal}\}},\qquad
J(w)=H(w)-(\alpha/e)I(w).
$$

The local contribution in units of $\log p$ is $\mathbb E J(w)-\alpha d_p$.
Indeed, by the product formula we may subtract the mean of the three
logarithms of absolute values from the local maximum at every place. The
archimedean contribution is nonnegative. At any prime over $p$ the sign
average has the same distribution, by Galois conjugacy. The normalization of
the radical accounts for $1/e$. The minimum of $w$ occurs at least twice,
so $H(w)\ge I(w)/(3e)$.

Write

$$
t=v_p(b),\quad r_i=v_p(D_i),\quad r=\max r_i,\quad R=\sum r_i,\quad
g_{ik}=v_p(D_i-D_k),\quad G=\sum_{i<k}g_{ik}.
$$

We claim that for every odd $p$,

$$
\mathbb E J(w)-\alpha d_p\ \ge\
c t-\tfrac\alpha2 R-\tfrac{\alpha-1/3}{2}G,\qquad
c=\tfrac{4-3\alpha}{8}.
\tag{4}
$$

Here $e=1$ or $2$ and $d_p=1-1/e$, by tame ramification.

### At least two factors of $p$ in $\prod D_i$, counted with multiplicity

Assume $R\ge2$. If $2t\le r$, the lower bound $-\alpha+1/(3e)$ suffices.
In fact $ct-\alpha R/2\le-(\alpha-c)R/2\le-\alpha+1/8$.
If $2t>r$, the four $Y_i$ are units with squares reducing to $-q$.
After fixing the signs, a difference of two of them has valuation zero
when their reductions differ and $2t+g_{ik}-r_i-r_k$ otherwise, by (3).
With probability $3/8$ the reductions split two against two. Two of the
three entries are then units and the remaining entry has valuation at
least $4t-R$. Consequently the left side of (4) is at least
$t/2-R/8-\alpha$. This suffices because
$(1/2-c)t+(\alpha/2-1/8)R\ge3\alpha/8+\alpha-1/4\ge\alpha$.

### Zero or one factor of $p$ in $\prod D_i$

Here $e=1$ if $R=0$ and $e=2$ if $R=1$. If $t>0$ then $R=0$,
since $p\mid b,D_i$ would force $p\mid x_i$, hence $p^2\mid D_i$
by $p\nmid q$.

For $t=0$ write $w=(-R/2,-R/2,-R/2)+\xi$. When $R=1$ the one
exceptional $Y_i$ has valuation $-1/2$ and all the others have nonnegative
integral valuations. Each pair containing the exceptional term contributes
exactly $-1/2$ and has $g_{ik}=0$. All other differences have nonnegative
integral valuations with expectation $g_{ik}/2$ by (3). Thus $\xi$ is
nonnegative integral with $\mathbb E\sum\xi_\nu=G/2$. If $I(w)=1$, then
$H(w)\ge1/3$ and $\sum\xi_\nu\ge1$. This gives
$\mathbb E J(w)\ge-(\alpha-1/3)G/2$, proving (4) since $d_p=R/2$.

For $t>0$ the four $Y_i$ are again units. The two-against-two split
gives $J(w)\ge4t/3-\alpha$. In every other case the three valuations
would be equal upon ignoring all $g_{ik}$ in the rule for equal
reductions. Thus $J(w)$ in those other cases is at worst $-(\alpha-1/3)$,
and can be negative only if some $g_{ik}>0$ occurs on a pair with equal
reductions. The probability of such a pair is at most $G/2$ by the union
bound. Hence

$$
\mathbb E J(w)\ge\tfrac38(4t/3-\alpha)-(\alpha-1/3)G/2
\ge ct-(\alpha-1/3)G/2 .
$$

### The prime 2

Here $t=0$ by oddness. Every multiquadratic extension of $\mathbb Q_2$ is
contained in $\mathbb Q_2(\zeta_8,\sqrt5)$, since $-1,2,5$ generate the
squareclasses. The latter is an unramified quadratic extension of
$\mathbb Q_2(\zeta_8)$, with normalized discriminant exponent at most
$2$ by the discriminant of $X^4+1$. The discriminant tower formula gives
$d_2\le2$. If $e=2$ the extension over the maximal unramified subfield is
quadratic with discriminant exponent at most $3$ (use a square root of
an element of valuation zero or one), so $d_2\le3/2$. If $e=1$, $d_2=0$.
Thus for $e=1,2,4$ the local contribution is at least
$-9\alpha/4+1/12$. Among five distinct integers at least four pairs
coincide mod $2$ and at least one pair coincides mod $4$, giving $R+G\ge5$.
Since $9\alpha/4-1/12\le 5(\alpha-1/3)/2+1/2$, (4) holds at $2$ with
an additional loss of $1/2$. Summing proves (1).

## Passing to a minimal counterexample

Use the [normalization and step estimate](strong-rudin.tex). There are
$K\ge22$ hits at indices starting at $0$ and ending before $3K^2/8$,
with $24\mid q$, $a>0$, and $q\ge4P_K$. Among the last $K-1$ hits, take
five consecutive ones of smallest span $L$. Summing overlapping spans
counts each consecutive gap at most four times. Hence

$$
L<\frac{3K^2}{2(K-5)}<2K .
$$

For five points in an interval of length $L$,

$$
V\le\frac{3\sqrt{21}}{38416}L^{10}.
$$

Indeed rescale the interval to $[0,1]$. At a maximum the endpoints are
used. The logarithm of the product is strictly concave in the three
interior points (already the terms from the endpoints are strictly
concave), hence the maximizer is symmetric. Substitution of
$0,(1-u)/2,1/2,(1+u)/2,1$ gives $u^3(1-u^2)^2/256$ with maximum at
$u^2=3/7$. In particular $V<(2/5)K^{10}$.

Average (1) over the five pivots. Each has $x_j>\sqrt q$ and the mean of
$\log B_j$ is $(2/5)\log V$. Consequently

$$
\tfrac{4-3\alpha}{16}\log q
< C_\alpha+(\alpha/2-1/10)\log V+\tfrac12\log2
< C_\alpha+(5\alpha-1)\log K,
$$

where $(2/5)\log(5/2)>(1/2)\log2$. This gives (2).

The [all-length proof under a numerical hypothesis](strong-reductions.pdf)
uses only the published finite input through length 52 and so starts at
$K=13$. For $13\le K<20$ the same argument gives $L<5K/2$ and
$V<4K^{10}$, while for $20\le K<22$ we still have $L<2K$.
At $\alpha=6/5$ one obtains
$$
\log q<200\log K+40C_{6/5}+50\mathbf1_{K<20}.
$$
The step lower bounds there contradict this inequality for every $K\ge13$
if $C_{6/5}\le75$. This explicit constant is a further hypothesis.

[Finite-place examples](../tests/check_pivot.py) test (4) at both
endpoints of the affine dependence on $\alpha$. The examples are a check
on the local calculation only.
