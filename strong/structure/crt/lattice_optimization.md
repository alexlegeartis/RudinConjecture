# Exact optimization of the positive center lattice

Let \(D=\{0=d_0<\cdots<d_{m-1}=H\}\), m≥3, be an integer shape with gcd of its nonzero offsets equal to 1. Let

\[
G=\gcd_{i<j}|d_id_j(d_i-d_j)|.
\]

Choose integers e_i with \(\sum e_i d_i=1\), and take

\[
s\equiv-\sum e_i d_i^2\pmod G.
\]

Then \(d_i(d_i+s)\equiv0\pmod G\). The residue s is independent of the Bezout choice: a change e_i→e_i+f_i with \(\sum f_i d_i=0\) gives \(\sum f_i d_i^2\equiv0\pmod G\), as follows by multiplying the existing congruences by f_i and summing.

## Construction from every positive lattice point

For integers c,h≥1 with \(c\equiv sh\pmod G\), put

\[
x_i=c+2hd_i,\qquad q=4hG.
\]

Then

\[
\frac{x_i^2-x_0^2}{q}=\frac{d_i(c+hd_i)}G\in\mathbb Z.
\]

The resulting progression is positive and has length

\[
N=1+\frac H G(c+Hh).
\]

Common factors of c and h are permitted. Excluding them can lose the optimum.

## Why every positive realization is represented

Suppose an arbitrary progression with positive difference q contains roots

\[
x_i=x_0+g d_i,\qquad x_0,g\in\mathbb Z_{>0}.
\]

The congruences say \(q\mid g d_i(2x_0+g d_i)\). Subtracting cross-multiples gives \(q\mid g^2d_id_j(d_i-d_j)\), hence \(q\mid g^2G\). Multiplying the original congruences by G and subtracting this divisibility yields \(q\mid2gGx_0d_i\) for every i. Primitivity therefore gives \(q\mid2gGx_0\).

Consequently

\[
h=\frac{g^2G}{q},\qquad c=\frac{2gGx_0}{q}
\]

are positive integers. A Bezout combination of the original congruences gives \(q\mid g(2x_0-gs)\); hence \(c-sh\) is a multiple of G. The lattice realization has exactly the original square indices, because

\[
\frac{d_i(c+hd_i)}G
=\frac{g d_i(2x_0+g d_i)}q.
\]

Thus the minimum lattice cost gives the exact shortest positive progression containing this oriented shape, independent of the initially chosen modulus or common factors of roots:

\[
\Phi(D)=\frac H G
\min_{\substack{c,h\ge1\\c\equiv sh\pmod G}}(c+Hh),
\qquad N_{\min}(D)=1+\Phi(D).
\]

In particular \(\Phi(D)\) is an integer.

## A logarithmic exact algorithm

For a candidate integer cost M, let \(K=\lfloor(M-1)/H\rfloor\). For a fixed h between 1 and K, write \(c=sh+kG\). The number of integers k with \(1\le c\le M-Hh\) is

\[
\left\lfloor\frac{M-(H+s)h}{G}\right\rfloor
-\left\lfloor\frac{-sh}{G}\right\rfloor.
\]

The total number of positive lattice points below the line c+Hh=M is therefore

\[
C(M)=\sum_{h=1}^K
\left(
\left\lfloor\frac{M-(H+s)h}{G}\right\rfloor
-\left\lfloor\frac{-sh}{G}\right\rfloor
\right).
\]

Both sums can be evaluated by the Euclidean floor-sum algorithm in O(log G) arithmetic operations, with signed slopes handled by integer quotient and remainder. Binary search on M between H+1 and H+s (where s is represented in {1,…,G}) finds the minimum in O(log²G) operations. A second binary search on prefix sums in h recovers the first minimizing h, and c is its least positive residue sh modulo G.

The implementation uses arbitrary-precision integers. Its search interval in M has width at most G, even when H>G. The arithmetic-operation bound does not mean constant bit cost for arbitrarily large integers.

## Exact examples and orientation

For \(D=\{0,14,65,170\}\),

\[
G=46410,\quad s=9931,\quad
(c,h)=(3245,5),\quad \Phi=15.
\]

The shortest progression has N=16 and square indices 0,1,5,15. The lattice roots are 3245,3385,3895,4945 with q=928200; dividing the roots by 5 and q by 25 gives the same index pattern with roots 649,677,779,989 and q=37128. Notice gcd(c,h)=5: primitive lattice vectors would miss this optimum.

For the reflected shape \(D^*=170-D=\{0,105,156,170\}\),

\[
G=46410,\quad s^*=36139,\quad
(c,h)=(381,9),\quad\Phi=7.
\]

Here N=8 and the indices are 0,3,6,7. Dividing the lattice roots by 3 gives roots 127,757,1063,1147 with q=185640. Thus reflection of the root shape can change its minimum cost; a search that identifies reflected shapes must retain the smaller of their two costs.

For the four-root family in `four_root_family.md`, the small-center criterion proves that h=1 is uniquely optimal for every parameter, so its exact minimum is N=304+680t.

## Verification scope

`lattice_optimizer.py` was checked against 35,721 direct signed floor sums, and against direct minimization for all 18,300 triples with 1≤G≤60, 1≤H≤10, and 0≤s<G. The original shape and nine family parameters, through t=10¹², were then optimized exactly. These finite checks support the implementation; the displayed floor-count identity and Euclidean recursion are the mathematical basis of the algorithm.
