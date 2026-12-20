# An exact positive-lattice formulation of Rudin's conjecture

**Status:** This is an audited reformulation, not a proof of the required uniform inequality. It retains both the width and the center of the root interval. All lattice points with positive coordinates must be allowed, including those with a nontrivial coordinate gcd.

## 1. Primitive offset data

Let

\[
D=\{0=d_0<d_1<\cdots<d_{m-1}=H\},\qquad m\ge3,
\qquad \gcd(d_1,\ldots,d_{m-1})=1.
\]

Define the positive integer

\[
G=G(D)=\gcd_{1\le i<j<m}|d_i d_j(d_i-d_j)|.
\]

It is positive because there are at least two distinct positive offsets. It is even: for any integers a,b, the product ab(a-b) is even.

Choose integers e_i such that \(\sum_i e_i d_i=1\), and set

\[
s=-\sum_i e_i d_i^2\pmod G.
\]

The identity

\[
d_i(d_i+s)=\sum_j e_j d_i d_j(d_i-d_j)\equiv0\pmod G
\tag{1}
\]

holds for every i. Here one may first take the displayed integral representative of s and then reduce it modulo G.

### Uniqueness, parity, and the unit property

The residue s is independent of the Bezout coefficients. Indeed, if s and s' both satisfy (1), then G divides every \(d_i(s-s')\). A Bezout combination gives \(G\mid s-s'\).

Also, s is odd because \(d_i^2\equiv d_i\pmod2\), and hence \(s\equiv-1\pmod2\). Finally,

\[
\boxed{\gcd(s,G)=1.}
\]

For if a prime p divided both s and G, (1) would imply p divides every \(d_i^2\), contradicting the primitivity of D. This argument includes p=2 without any exception. In particular, the least positive representative satisfies \(1\le s\le G-1\).

## 2. The exact lattice congruence

For any integers c,h,

\[
\boxed{
G\mid d_i(c+h d_i)\text{ for every i}
\quad\Longleftrightarrow\quad
c\equiv sh\pmod G.
}
\tag{2}
\]

The reverse implication follows immediately from (1). For the forward implication, take the Bezout combination:

\[
\sum_i e_i d_i(c+h d_i)
=c+h\sum_i e_i d_i^2
\equiv c-sh\pmod G.
\]

Thus define the index-G lattice

\[
\Lambda_D=\{(c,h)\in\mathbb Z^2:c-sh\in G\mathbb Z\}
=\mathbb Z(G,0)+\mathbb Z(s,1).
\]

Its determinant is G. Its intersection with the strictly positive quadrant is nonempty, since \((s,1)\) belongs to it.

Define

\[
\boxed{
\Phi(D)=\frac HG
\min_{\substack{(c,h)\in\Lambda_D\\ c\ge1,\ h\ge1}}
(c+Hh).
}
\tag{3}
\]

The minimum exists: the objective is a positive integer, and at least one admissible point exists. In fact \(\Phi(D)\) is a positive integer, because (2) applied to \(d_i=H\) gives \(G\mid H(c+Hh)\) for every admissible pair.

## 3. Every positive lattice point gives an actual square progression

For an admissible pair \((c,h)\), put

\[
x_i=c+2h d_i,\qquad q=4hG,
\qquad n_i=\frac{d_i(c+h d_i)}G.
\]

All x_i are positive integers, all n_i are nonnegative integers, and

\[
x_i^2=c^2+q n_i.
\]

Because c,h are positive, the n_i increase strictly with d_i. Their span is

\[
n_{m-1}-n_0=\frac{H(c+Hh)}G.
\tag{4}
\]

In particular a minimizing lattice point realizes the m squares in an arithmetic progression of length \(1+\Phi(D)\). The displayed q need not a priori be the maximal possible common difference for a nonminimizing lattice point; that is handled in the next section.

## 4. Every actual realization gives a lattice point of no greater span

Take arbitrary positive integers u,v and the roots

\[
y_i=u+v d_i.
\]

Let

\[
\delta=\gcd(2u,v),\qquad c=\frac{2u}{\delta},
\qquad h=\frac v\delta,
\qquad R=\gcd_i d_i(c+h d_i).
\]

Then \(c,h>0\) and \(\gcd(c,h)=1\).

First, \(\gcd(R,h)=1\). Otherwise, a prime p dividing R and h would divide every \(c d_i\). Since p does not divide c, it would divide all d_i, a contradiction.

Next, R divides G. For every i,j,

\[
h d_i d_j(d_i-d_j)
=d_j[d_i(c+h d_i)]-d_i[d_j(c+h d_j)].
\]

The right side is divisible by R; cancellation of h is legitimate because \(\gcd(R,h)=1\). Taking the gcd over i,j proves \(R\mid G\).

The same Bezout combination as in Section 2 gives \(R\mid c-sh\). Therefore, with

\[
\lambda=G/R,\qquad (C,K)=(\lambda c,\lambda h),
\]

we have \((C,K)\in\Lambda_D\), with positive integer coordinates.

The maximal common difference among the square values is exactly

\[
\begin{aligned}
g_y&=\gcd_i(y_i^2-u^2)\\
&=\gcd_i\bigl(v d_i(2u+v d_i)\bigr)\\
&=v\delta R.
\end{aligned}
\tag{5}
\]

Hence their shortest containing arithmetic progression has index span

\[
\begin{aligned}
S(u,v)
&=\frac{(u+vH)^2-u^2}{g_y}\\
&=\frac{H(c+hH)}R\\
&=\frac{H(C+HK)}G
\ge\Phi(D).
\end{aligned}
\tag{6}
\]

Equations (4) and (6) prove the exact interpretation

\[
\boxed{
\Phi(D)=\min_{u,v\in\mathbb Z_{>0}}
\frac{(u+vH)^2-u^2}
{\gcd_i((u+v d_i)^2-u^2)}.
}
\tag{7}
\]

Thus \(1+\Phi(D)\) is the shortest possible arithmetic-progression length among all positive integer root configurations with this primitive offset shape. The shape here uses positive scaling and anchoring at the least root; reflection is a different shape unless explicitly identified and analyzed.

For a minimizing lattice point, its realization in Section 3 must already have maximal common difference \(4hG\). If a larger gcd shortened it, (6) would produce a lattice point beating the minimum. Dividing all roots by a common factor, when present, leaves the index span unchanged.

## 5. Exact equivalence with the main Rudin conjecture

The following two statements are equivalent up to an absolute change of constant.

1. Every arithmetic progression of N positive integers and positive common difference contains at most \(C\sqrt N\) squares.
2. Every primitive D as above satisfies

\[
\boxed{|D|^2\le C'(1+\Phi(D)).}
\tag{8}
\]

If the first statement holds, apply it to the realization from a minimizing lattice point.

Conversely, take the positive roots of all squares in an arbitrary progression. When there are at least three, write them as \(u+vD\), where v is the gcd of their root differences and D is primitive. Their shortest containing progression has span at most N-1, since its maximal common difference is at least the original common difference. Equation (6) gives \(\Phi(D)\le N-1\), and (8) proves the desired bound. Cases with at most two roots are absorbed into the absolute constant.

**Equation (8) is unproved.** The reduction is useful because it makes the exact center-and-scale optimization explicit, but it is not a substitute for the missing uniform estimate.

## 6. Why nonprimitive lattice vectors cannot be omitted

For

\[
D=\{0,14,65,170\},\quad G=46410,\quad s=9931,
\]

the exact minimum occurs at

\[
(c,h)=(3245,5),\qquad \Phi(D)=15.
\]

The roots from Section 3 are \(3245,3385,3895,4945\), all divisible by 5. After division by 5, they are

\[
649,\quad677,\quad779,\quad989,
\]

whose squares lie at indices \(0,1,5,15\) in the progression with first term \(649^2\) and difference \(37128\). The pair (3245,5) is not primitive in \(\mathbb Z^2\), but it is essential to the optimum. Restricting to \(\gcd(c,h)=1\) would lose valid realizations whose normalized modulus uses a proper divisor of G.

## 7. Exact optimization and a simple optimality certificate

For fixed \(M,H,G,s\), positive lattice points satisfying \(c+Hh\le M\) are counted by

\[
\sum_{h=1}^{\lfloor(M-1)/H\rfloor}
\left[
\left\lfloor\frac{M-(H+s)h}{G}\right\rfloor
-\left\lfloor\frac{-sh}{G}\right\rfloor
\right].
\tag{9}
\]

Indeed, write \(c=sh+Gk\); the admissible k satisfy

\[
\left\lfloor\frac{-sh}{G}\right\rfloor+1
\le k\le
\left\lfloor\frac{M-(H+s)h}{G}\right\rfloor.
\]

The two sums in (9) admit the signed Euclidean floor-sum algorithm. Binary search for the first M with positive count, followed by binary search for the least h at that M, gives an exact optimizer with \(O(\log^2G)\) Euclidean operations. The independent implementation is in `../crt/lattice_optimizer.py`; its count formula, signed recurrence, bounds, and recovery step have been audited.

A useful direct certificate is

\[
s>0,\qquad s(s+H)<GH.
\tag{10}
\]

It implies \(s<G\) and makes \((c,h)=(s,1)\) the unique minimizer. Before the first modular wrap, \(sh<G\), the least positive residue is sh and the objective is \(h(s+H)\). At and after the first wrap, \(h\ge G/s\), so

\[
c+Hh>HG/s>s+H.
\]

For the independently verified four-root family, use

\[
\begin{aligned}
r&=1378+3094t,\quad t\ge0,\\
H&=17(2r+3)(5r-1),\\
G&=1547(2r+3)(r+5)(5r-1)(3r-2),\\
s&=60r^3+129r^2-252r-79.
\end{aligned}
\]

The exact factorization is

\[
\begin{aligned}
GH-s(s+H)=2(r+5)(3r-2)\bigl(&1314350r^4+3417190r^3\\
&+1434977r^2-1023233r+118859\bigr)>0.
\end{aligned}
\]

The quartic factor is positive for r≥1, and s is positive for r≥2. Therefore (10) applies and

\[
\boxed{\Phi(D_t)=\frac{20r+13}{91}=303+680t.}
\]

This shows that the growing center penalty in that critical-width four-root family is unavoidable even after optimizing over all positive centers and integer root scales.

## 8. Exact equivalence for the stronger critical-width question

For a fixed primitive shape D, the following are equivalent:

1. Some positive integer roots \(u+vD\), with \(u,v>0\), have equal squares modulo a positive integer q and root span at most \(\sqrt q\).
2. \(G(D)\ge H^2\).

For sufficiency, take the least positive representative s above and use the roots \(s+2D\) modulo \(4G\). Their span is \(2H\le\sqrt{4G}\).

For necessity, use the quantities from Section 4. The modulus q divides the maximal square-difference gcd, so

\[
q\le v\delta R\le v^2G,
\]

because \(\delta\mid v\) and \(R\mid G\). The critical-width assumption gives

\[
v^2H^2\le q\le v^2G,
\]

and hence \(H^2\le G\). Both directions include equality at the interval boundary. Strict root width corresponds to \(G>H^2\) by the same argument and construction.

Therefore the conjecture of a uniform bound on the number of roots of one square congruence in an interval of length \(\sqrt q\) is exactly the assertion

\[
\sup\{|D|:\ D\text{ primitive},\ G(D)\ge H(D)^2\}<\infty.
\]

This is a stronger sufficient target than the main Rudin estimate. To see the implication directly, roots of squares in an N-term progression of common difference q have total root span at most \(\sqrt{q(N-1)}\). Partitioning this interval into at most \(1+\sqrt{N-1}\) intervals of length \(\sqrt q\) gives the desired square-root bound if each such interval contains only a bounded number of roots.

In contrast, the exact main-conjecture target (8) retains \(\Phi(D)\), and hence the necessary center cost. A critical shape can have large \(\Phi(D)\), as the explicit four-root family demonstrates. The height condition \(G\ge H^2\) alone does not account for this cost.
