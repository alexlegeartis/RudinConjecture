# Polynomial offset obstructions for critical quadratic-root clusters

This is a self-contained working proof, not a claimed solution of Rudin's conjecture. The claims concern one fixed polynomial family; their constants may depend on its coefficients. They do not exclude elliptic, rational-function families of unbounded degree after clearing denominators, or unrelated integer configurations.

## 1. The integer invariant and an additive obstruction

For a set of distinct integers containing 0,

\[
D=\{0,d_1,\ldots,d_{m-1}\},\qquad
G(D)=\gcd_{1\le i<j<m}|d_i d_j(d_i-d_j)|,
\]

write \(H=\max D-\min D\). The definition is independent of the choice of anchor: an arbitrary triple Vandermonde determinant is an integer linear combination of the three anchored determinants on its pairs. Thus translating all points does not change the gcd.

If \(\gcd(d_1,\ldots,d_{m-1})=1\) and the roots \(u+2d_i\) (including \(u\)) have equal squares modulo \(4Q\), then \(Q\mid G(D)\). Conversely, choose integers \(e_i\) with \(\sum e_i d_i=1\), and put \(s=-\sum e_i d_i^2\). For each i,

\[
d_i(d_i+s)=\sum_j e_j d_i d_j(d_i-d_j),
\]

so every \(Q\mid G(D)\) supports the root congruences after choosing \(u\equiv s\pmod Q\). Also \(s\) is odd because \(d_i^2\equiv d_i\pmod2\). This recovers an odd center when Q is even. The root span is \(2H\), and \(G(D)>H^2\) is the critical inequality in the maximal-modulus normalization \(q=4G(D)\).

**Lemma 1 (parallelograms are impossible at critical width).** If four distinct roots of one square congruence modulo q have the form

\[
t,\quad t+a,\quad t+b,\quad t+a+b,
\]

then \(q\mid2ab\). Their span is \(L=|a|+|b|\), so

\[
q\le2|ab|\le L^2/2.
\]

Indeed, subtract the three square differences to obtain \(2ab\). The same argument for a three-term arithmetic progression gives \(q\mid2a^2\). Consequently a root set in an interval of length \(\sqrt q\) has no equality between two distinct unordered pair sums, even if repetition inside a pair is allowed: it is an additive Sidon set.

For primitive D containing a parallelogram, the invariant formulation gives \(G(D)\le H^2/2\) directly: the congruences in the preceding paragraph give \(G(D)\mid2ab\) for parallelogram steps a,b in the offset coordinates. This bound does not rely on the parity of G.

## 2. Families and specialization

Let \(D_0(T),\ldots,D_{m-1}(T)\in\mathbb Z[T]\) be pairwise distinct polynomials, with \(D_0=0\), and assume

\[
\gcd_{\mathbb Q[T]}(D_1,\ldots,D_{m-1})=1.
\]

Let \(h=\max_i\deg D_i\ge1\). At an integer t for which the values are distinct, define

\[
g_t=\gcd_i |D_i(t)|,\quad
\widetilde D(t)=\{D_i(t)/g_t\},\quad
H_t=\operatorname{diam}\widetilde D(t),\quad
G_t=G(\widetilde D(t)).
\]

The common polynomial gcd assumption implies that \(g_t\) divides one fixed nonzero integer: clear denominators in a polynomial Bezout identity. Thus \(g_t=O(1)\). Since \(D_0=0\) and at least one polynomial has degree h, \(H_t\asymp |t|^h\) as \(|t|\to\infty\).

Let F be a primitive integral representative of the polynomial gcd

\[
\gcd_{\mathbb Q[T]}
  \{D_iD_j(D_i-D_j):1\le i<j<m\}.
\]

The quotient polynomials after removing F have gcd 1 in \(\mathbb Q[T]\). A second Bezout identity, with all denominators cleared, implies

\[
\gcd_{i<j}|D_i(t)D_j(t)(D_i(t)-D_j(t))|
\ \mid\ C F(t)
\]

for one fixed nonzero integer C and every integer t. In particular

\[
G_t=O(|t|^{\deg F}),\qquad
G_t/H_t^2=O(|t|^{\deg F-2h}).
\]

Values t that are zeros of F, or at which two D_i coincide, form a finite exceptional set. No asymptotic claim depends on them.

If the original family has a nonconstant common polynomial factor, remove it over \(\mathbb Q[T]\) and multiply the residual polynomials by one fixed integer to make them integral. Pointwise primitive normalization yields the same integer shape, up to a global sign, at all nonexceptional specializations. Therefore the theorem below applies whenever the reduced family has degree 1 or 2. If its degree is 0, the primitive shape is fixed and there is no growing family to exclude.

## 3. The local two-value condition

For every complex zero \(\alpha\) of F, some \(D_i(\alpha)\ne0\), since the D_i have polynomial gcd 1. The triple-product condition then implies that there is a unique nonzero value \(b_\alpha\) such that

\[
D_i(\alpha)\in\{0,b_\alpha\}\quad\text{for every i}.
\]

If \((T-\alpha)^e\mid F\), every D_i in the zero class vanishes to order at least e, and every difference D_i-D_j within the nonzero class vanishes to order at least e. This follows by choosing a member of the opposite class in the cubic product; the other two factors are units at \(\alpha\).

## 4. Linear-family theorem

**Theorem 2.** If h=1 and m≥4, then \(G_t<H_t^2\) for all sufficiently large \(|t|\). More precisely, either the polynomial family contains an additive parallelogram, which excludes critical width at every specialization with distinct values, or \(\deg F\le1\) and \(G_t/H_t^2=O(1/|t|)\).

**Proof.** At a root of F of multiplicity at least 2, each of the two value classes contains at most one distinct linear polynomial, by the preceding local condition. That would give m≤2. Thus F is squarefree. If it has two distinct roots, evaluation at them is injective for degree≤1 polynomials. The m distinct polynomial values give m distinct binary vectors in \(\{0,1\}^2\), so m≤4. If m=4 all four labels occur; the equality between sums of opposite corners, and injectivity of evaluation, give an additive parallelogram of polynomials. Otherwise F has degree≤1 and Section 2 applies. ∎

## 5. Quadratic-family theorem

**Theorem 3.** If h=2 and m≥5, then \(G_t<H_t^2\) for all sufficiently large \(|t|\). More precisely, either the polynomial family contains an additive parallelogram, or \(\deg F\le3\) and \(G_t/H_t^2=O(1/|t|)\).

**Proof: repeated roots.** Suppose \(\deg F\ge4\). A root of multiplicity e≥3 would put at most one distinct degree≤2 polynomial in each of its two value classes, so m≤2, impossible. If a root \(\alpha\) has multiplicity 2, at least three of the m≥5 polynomials belong to one value class. Every pairwise difference among these three is a scalar multiple of \((T-\alpha)^2\); the scalars are distinct, because the polynomials are distinct. Since \(\deg F\ge4\), F has another root \(\beta\ne\alpha\) (otherwise its multiplicity at \(\alpha\) would be ≥4). Evaluating the three polynomials at \(\beta\) gives three distinct values, contrary to Section 3. Therefore F is squarefree.

**Proof: four evaluation points.** Choose four distinct roots \(\alpha_1,\ldots,\alpha_4\) of F. Degree≤2 polynomial evaluation at these four points satisfies the unique relation

\[
\sum_{j=1}^4 w_j D(\alpha_j)=0,
\qquad
w_j=\left(\prod_{k\ne j}(\alpha_j-\alpha_k)\right)^{-1}.
\]

Every w_j is nonzero. Put \(D_i(\alpha_j)=b_jv_{ij}\), where \(b_j\ne0\) and \(v_{ij}\in\{0,1\}\). All m binary vectors are distinct: identical vectors would make the difference of two quadratic polynomials vanish at four points. They satisfy

\[
\sum_{j=1}^4 c_jv_{ij}=0,\qquad c_j=w_jb_j\ne0.
\]

The coefficients c_j may be complex. Choose a real-linear functional \(\ell:\mathbb C\to\mathbb R\) for which all \(\ell(c_j)\ne0\); only finitely many lines of functionals are forbidden. Applying it preserves every displayed equality. Complement the j-th binary coordinate whenever \(\ell(c_j)<0\). The transformed vectors then lie in one fixed level set of a strictly positive weighted sum.

Such a family is an antichain under inclusion. An antichain in the four-element Boolean lattice with at least five members consists entirely of two-element subsets: if it included a singleton, the remaining sets would form an antichain on the other three coordinates and hence have size at most three; the triple case follows by complementation; the empty/full-set cases allow only one member. There are six two-element subsets, in three complementary pairs. Any five of them contain two complete complementary pairs. Consequently four distinct original binary vectors satisfy

\[
v_a+v_b=v_c+v_d.
\]

Coordinate complements preserve this equality. The polynomial \(D_a+D_b-D_c-D_d\), of degree at most 2, vanishes at all four \(\alpha_j\), so it is zero. This is an additive parallelogram. Lemma 1 excludes critical width for every distinct specialization. If \(\deg F\le3\), Section 2 gives the asserted decay. ∎

The only combinatorial fact used above for three coordinates is the elementary maximum antichain size 3, a special case of Sperner's theorem. It can also be checked directly by sizes 0,1,2,3.

## 6. Low-center polynomial families and the genus-one obstruction

Let \(u,D_i,F\in\mathbb Q[T]\), with F nonzero, and suppose \(F\mid D_i(u+D_i)\). If \(\deg D_i\le h\), \(\deg u\le h\), and \(\deg F\ge2h\), then

\[
D_i(u+D_i)=c_iF
\]

with constants \(c_i\in\mathbb Q\), and

\[
(u+2D_i)^2=u^2+4c_iF.
\]

For four distinct c_i, these four polynomial roots define a rational map from \(\mathbb P^1\) to the smooth genus-one curve parametrizing four squares at the four fixed positions c_i. The map extends to a morphism because the curve is projective and smooth. Riemann–Hurwitz forbids a nonconstant map from \(\mathbb P^1\) to a genus-one curve. The map is therefore constant: all four roots are constant multiples of a common polynomial, and u² and F are constant multiples of its square.

When all roots are positive for large positive t, distinct roots yield distinct c_i: equal squares would otherwise make two polynomial roots equal. Thus a nondegenerate polynomial family with at least four distinct positive roots cannot have both a critical-degree modulus and a center of degree at most h. An apparently promising high-center family has to be assessed using its arithmetic-progression span,

\[
1+\frac{H(t)(u(t)+H(t))}{F(t)},
\]

which includes the center and can be much larger than its root-width ratio suggests. Here a degree-zero progression span means that this rational function remains bounded at infinity, together with the stated polynomial divisibilities. Each polynomial quotient position must then be constant. Any fixed such family with at least four distinct positive square values is degenerate by the same argument.

This last statement does not by itself provide a uniform bound as the number of roots or the degrees of the family grow.
