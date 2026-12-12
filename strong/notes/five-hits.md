# Five square terms give a rational abc triple

This is a supplementary derivation from the Strong Rudin investigations. The triple and the estimates below are unconditional. The last section gives **eventual equality only**, conditional on a strengthened abc bound. No uniformity conjecture about a family of number fields enters the calculation.

## Statement

Take five positive hits in a primitive progression. Shift the first hit to index zero and write

$$
0=n_0<n_1<n_2<n_3<n_4=L,\qquad x_i^2=a+qn_i,\qquad a,q>0,\qquad \gcd(a,q)=1.
$$

Put $V=\prod_{i<j}(n_j-n_i)$ and $V_i=\prod_{j<k,\ j,k\ne i}(n_k-n_j)$. Write $g=\gcd_i V_i$ and $b_i=(-1)^i V_i/g$. There is an explicit triple of pairwise coprime positive integers $u+v=c$ with $R=\operatorname{rad}(uvc)$ satisfying

$$
\log c\le 4L^6\log(qL),\qquad
\log(c/R)\ge\tfrac12\log q-\tfrac58\log\big(V/(4g)\big).
$$

The second bound can be negative for small steps. Its usefulness is that the loss in it is logarithmic in $L$, even when the height of the triple is much larger.

## Cancellation and the integer triple

The cofactors of the four-row Vandermonde matrix give

$$
\sum_i b_i n_i^j=0\quad (0\le j\le3),\qquad \sum_i b_i n_i^4=V/g.
$$

In particular both signs have the same total weight $D=\sum_{b_i>0}b_i$. There are two negative cofactors, each bounded in magnitude by $L^6$, so $D\le2L^6$. Set

$$
A=\prod_{b_i>0}(a+qn_i)^{b_i},\qquad
B=\prod_{b_i<0}(a+qn_i)^{-b_i}.
$$

The formal expansion of $\sum_i b_i\log(1+n_i z)$ has order four at zero. Thus the two integer polynomials $\prod_{b_i>0}(1+n_i z)^{b_i}$ and $\prod_{b_i<0}(1+n_i z)^{-b_i}$ agree through degree three. Substitution of $z=q/a$ and multiplication by $a^D$ shows $q^4\mid B-A$. This is an integer polynomial identity and involves no division by a nonunit modulo $q$.

To check the sign, put $F(t)=\prod_i(t+n_i)$ and $T=a/q$. Partial fractions give

$$
\sum_i\frac{b_i}{t+n_i}=\frac{V}{g F(t)}.
$$

The function $\sum_i b_i\log(t+n_i)$ tends to zero at infinity. Integrating gives

$$
\log(B/A)=\frac{V}{g}\int_T^\infty\frac{dt}{F(t)}>0.
$$

Let $d=\gcd(A,B)$. Then $(u,v,c)=(A,B-A,B)/d$ is a primitive positive triple. Since $(d,q)=1$, we have $q^4\mid v$. Every prime factor of $uc$ divides $\prod_i x_i$. Therefore

$$
\frac{R}{c}\le\frac{\left(\prod_i x_i\right) q}{q^4}\left(1-\frac AB\right)
=q^{-1/2} F(T)^{1/2}\left(1-\frac AB\right).
$$

In particular the common factor $d$ disappears from the radical estimate.

## Controlling the real factor

By the arithmetic-geometric mean inequality on the reciprocals of $t+n_i$,

$$
\frac{d}{dt}F(t)^{1/5}
=\frac{F(t)^{1/5}}5\sum_i\frac1{t+n_i}\ge1.
$$

It follows that the integral above is at most $F(T)^{-4/5}/4$. With $J=V/(4g)$ and $z=F(T)>0$ we obtain

$$
z^{1/2}(1-A/B)\le z^{1/2}\min(1,Jz^{-4/5})\le J^{5/8}.
$$

The final inequality follows by splitting at $z=J^{5/4}$. This proves the defect bound. For the height bound use $x_4+x_0\le(x_4-x_0)(x_4+x_0)=qL$ and $c\le B\le x_4^{2D}$.

## What this implies under a recognized conjecture

The upper bound in [Robert, Stewart and Tenenbaum, Conjecture A, equation (1.5)](https://tenenb.perso.math.cnrs.fr/PPP/abc.pdf) implies $\log(c/R)\ll\sqrt{\log c}$. Indeed $R\le c^3$ and the iterated-log correction is bounded for large $R$. The implied constant is unspecified.

Since $V\le L^{10}$, the estimates imply, with $W=\log q$,

$$
W\ll\log L+L^3\sqrt{W+\log L},\qquad W\ll L^6.
$$

The second estimate follows by separating $W\le\log L$ and squaring in the other case, absorbing the linear term in $\log L$ if needed. If a sequence of counterexamples had unbounded lengths, their counts $K$ would tend to infinity. Normalize and trim as in [the determinant note](rudin-determinant.pdf), then take five hits with $L\le M<3K^2/8$. The resulting $W=O(K^{12})$ contradicts the unconditional growth $\log W\gg\sqrt{K/\log K}$ proved there for sufficiently large $K$.

This argument cannot certify all lengths. The upper bound has an unspecified constant. Classical abc at a fixed exponent instead gives an error of order $\varepsilon\log c+O_\varepsilon(1)$, which does not absorb the factor $L^6$ uniformly by this calculation.

[Exact examples](../tests/check_examples.py) check the cofactors, cancellation, sign, primitive triple and both inequalities using integer arithmetic.
