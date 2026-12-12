# Comparing two rank-one quartets at 2

The same method works when two indices are even and two are odd.
In this case a quartet may force a congruence depending on the step.
The comparison below is valid however large the step is. It also
gives a way to eliminate the parameter of odd multiplication.

**Example.** No nonconstant arithmetic progression of integers can
have squares at all five positions
$$
                            0,\ 5,\ 6,\ 13,\ 22 .
$$
The two quartets $(0,5,6,13)$ and $(0,5,13,22)$ force incompatible
residues modulo eight. Section 5 gives the details. This example
illustrates the method. We have no proof that an incompatible pair
occurs in every hypothetical counterexample to strong Rudin.

## 1. Input

Use positions $0,b,c,d$, with $\gcd(b,c,d)=1$. They may be in any
order. Suppose that $a+qn$ is a nonconstant primitive progression
with $8\mid q$, and that its terms at the four positions are squares.
They are all odd and nonzero. Put
$$
\begin{gathered}
 S=b+c+d,\quad A=bc+bd+cd,\quad \Delta=bcd,\quad B=S\Delta,\quad C=\Delta^2,\\
 U=4A-S^2,\qquad V=SU-8\Delta=(b+c-d)(c+d-b)(d+b-c),\\
 G=-U^3+32\Delta V .
\end{gathered}
$$
Consider the cubic and two points
$$
 \mathcal E:\ y^2=x^3+Ax^2+Bx+C,\qquad T=(0,\Delta),\qquad x(P)=\Delta q/a.
$$
Assume that $T$ is nontorsion and $P=[m]T$ for some odd $m$.
These are conclusions of the [rank-one and saturation tests](rank-window.md)
after translating the abscissa. They are unchanged by changing the
pivot, since the four origins on the quartic differ by points of
order two. In particular $U,V\ne0$, as also follows from the formulas
for $[2]T$ and $[3]T$ below.

### Conditions on the gaps

Write $\gamma=v_2(U)$ and $E=3+v_2(V)-2\gamma$. Require
$$
                  E\ge3,\qquad \gamma\le 2+v_2(\Delta).
\tag{1}
$$
For instance, this holds if $b,c,d$ are odd. It holds also if $b$
is twice an odd integer and $c,d$ are odd. Indeed
$U=4bc-(b+c-d)^2$. When $v_2(d-c)=1$ we have $\gamma=3$
and $v_2(V)\ge6$. Otherwise $\gamma=2$ and $v_2(V)\ge4$.

For an odd prime $p$, if some index is the only one in its residue class
modulo $p$, impose no condition. Otherwise there must be two pairs.
Call their within-pair gap valuations $\alpha,\beta$, and put
$$
                      \eta_p=\frac{2\alpha\beta}{\alpha+\beta}.
$$
Require $\eta_p\in\mathbb Z_2$ and either $\alpha=\beta$ or $p\mid q$.
Let $\mathcal B$ be the set of these primes with two pairs.

### The comparison

Use the 2-adic logarithm on $1+4\mathbb Z_2$ only. Define
$$
\begin{aligned}
 \delta &=\sum_{p\in\mathcal B}\eta_p\,\frac{\log(p^2)}8 ,
 & t_* &=-8V/U^2,\\
 k&=\frac18\log\left((U/2^\gamma)^2\right)-\delta ,
 & f&=\frac1{16}\log\left((UG/2^{4\gamma})^2\right)-2\delta ,\\
 L(t)&=1-St/4,
 & H(t)&=\frac{L(t)}{(t_*/2^E)L(t_*)}.
\end{aligned}
$$
All constants here are 2-adically integral, and $H(t)$ is a unit for
$t\in8\mathbb Z_2$. With $t=q/a$ one has
$$
 \boxed{\quad v_2(t)\ge E,\qquad
 -\,\frac{2^{E-3}\log a}{t}
 \equiv -H(t)\left(k-f+f H(t)t/2^E\right)\pmod {16} .\quad}
\tag{2}
$$
To evaluate $\log(1+2^j s)/2^j$ modulo sixteen for $j\ge3$ use
$s-2^{j-1}s^2$. No logarithms of large real numbers enter the test.

For translation and dilation, put $n=n_0+g i$ with $g>0$.
Apply (2) to $a'=a+n_0q,\ q'=gq$ when this pair is primitive.
If $t=q/a$ then $t'=gt/(1+n_0t)$. The comparison of two such
congruences is made in the same coordinate using
$$
 -\frac{\log a}{t}=
 \frac{\log(1+n_0t)}t
 +\frac g{1+n_0t}\left(-\frac{\log a'}{t'}\right).
\tag{3}
$$
When the two powers $2^{E-3}$ differ, first account for the different
moduli in (2). In the case $E=3$ throughout, (2) and (3) give a
function of just $t/8$ modulo sixteen for each quartet.

## 2. The parameter of odd multiplication

Write $\psi_j,\phi_j$ for the division polynomials, with
$W_j=\psi_j(T)$ and $\Phi_j=\phi_j(T)$, using signed $\psi_j$ and
$\Phi_{-j}=\Phi_j$. We use the identities in
[Sections 2 to 4 of the singleton argument](quartet-digit.md).
In particular
$$
 W_3=\Delta^2 U,\qquad W_4=4\Delta^4 V,\qquad W_5=\Delta^6 G,\qquad
 x([2]T)=-U/4,\qquad x([3]T)=\Delta t_* .
$$
Use $z=-x/y$ as parameter at the identity. At $[3]T$ the quotient
$y/\Delta$ is an odd unit since $v_2(t_*)=E\ge3$. Exactly one of the
two lines to $\pm T$ has slope of valuation $1-E$, using the sign for
which $v_2(y/\Delta\pm1)=1$. The sum point determined by that slope
has abscissa of valuation $2-2E$. It cannot be $[2]T$ since
$v_2(-U/4)\ge-2$. Hence $[4]T$ is in the formal group with
$v_2(z([4]T))=E-1$.

Choose the sign of $m$ so $m=1+4u$. For any nonzero integer $u$ let
$R=[4u]T$ and $\theta_u=1/x(R)$. The formal group gives
$$
    v_2(z(R))=E-1+v_2(u),\qquad
    v_2(\theta_u)=2(E-1+v_2(u)).
$$
Indeed the formal inverse is $z\mapsto-z$ and doubling has series
$2z+O(z^3)$. Define $t(u)=x([1+4u]T)/\Delta$. Addition to $T$ gives
$$
 t(u)= S\theta_u+2\Delta\theta_u^2+2\theta_u/z(R),\qquad
 v_2(t(u))=E+v_2(u).
\tag{4}
$$
The last summand has strictly smallest valuation. In particular $u\ne0$
for the progression in (2).

The invariant differential near $T$ is
$dt/(2\sqrt{1+St+At^2+\Delta t^3})$ with the square root starting at
one. The choice of branch agrees with translation from the above formal
disc. Indeed the addition formula gives
$y(T+R)/\Delta=-1+t(u)/z(R)$, which is $1\bmod4$, using
$\theta_u/z(R)^2=1+A\theta_u+B\theta_u^2+C\theta_u^3$.
Let
$$
             \ell(t)=\int_0^t(1+Sw+Aw^2+\Delta w^3)^{-1/2}\,dw
$$
denote its doubled primitive. Translation invariance, or the formal
group logarithm, gives
$\ell(t(u))=-u\,\ell(t_*)$, because $t(-1)=t_*$.

For $t\in8\mathbb Z_2$ we have $\ell(t)/t\equiv L(t)\bmod16$.
The two terms after $1-St/4$ are
$$
 \frac{3S^2-4A}{24}t^2
       -\frac{5S^3-12SA+8\Delta}{64}t^3 .
$$
They are multiples of eight and their sum is zero modulo sixteen.
For $j\ge4$ the term of degree $j$ has valuation at least
$j+1-v_2(j+1)\ge4$, by expanding the binomial series.
Consequently
$$
               \frac{u}{t(u)/2^E}\equiv-H(t(u))\pmod{16}.
\tag{5}
$$

## 3. A normalized first coordinate

For $m=1+4u$, $J=m^2-1$, put
$$
          a^*(u)=\frac{W_m^2}{\Delta^{J/2}2^{\gamma J/4}} .
$$
Thus $a^*(0)=1$, $a^*(-1)=(U/2^\gamma)^2$, and
$a^*(1)=(G/2^{3\gamma})^2$. All three are odd units.
Indeed
$$
 v_2(32\Delta V/2^{3\gamma})=2+v_2(\Delta)+E-\gamma\ge3 .
$$
It follows that $G/2^{3\gamma}\equiv-(U/2^\gamma)^3\bmod8$.
In particular $C_1=a^*(-1)a^*(1)\equiv1\bmod16$, since the eighth
power of an odd integer is one modulo sixteen.

We claim that for every nonzero $u$,
$$
 a^*(u)\equiv a^*(-1)^{-u} C_1^{u(u+1)/2}
                       \pmod {2^{7+v_2(u)}} .
\tag{6}
$$
For $h=2^j$, $j\ge0$, the addition identity for the division polynomials
gives
$$
 \frac{a^*(u+h)a^*(u-h)}{a^*(u)^2}
     =C_h(1-\Delta t(u)\theta_h)^2,\quad
 C_h=\frac{\Phi_{4h}^2}{\Delta^{(4h)^2}2^{\gamma(4h)^2/2}} .
$$
The value at $u=0,h=1$ confirms the definition of $C_1$.
At $h=1$ this recurrence also proves by induction that every $a^*(u)$
is an odd unit. The last square is one modulo $2^{8+2j}$ by (4).
Duplication gives
$$
 C_{2h}=C_h^4
 \left(1-2B\theta_h^2-8C\theta_h^3+(B^2-4AC)\theta_h^4\right)^2.
$$
The square on this line is one modulo $2^{10+4j}$. Hence
$C_h\equiv C_1^{h^2}\bmod 2^{8+2j}$ by induction. Divide $a^*(u)$
by the proposed expression in (6) to obtain $Z(u)$. We have
$Z(0)=Z(1)=1$ and
$$
            Z(u+h)Z(u-h)\equiv Z(u)^2\pmod{2^{8+2j}} .
$$
Taking $u=h$ proves $Z(2^j)\equiv1\bmod2^{7+j}$ by induction.
The same second difference on integer multiples of $2^j$ proves (6).

## 4. Correcting the odd-prime factors

At the actual multiplier $m$, the homogeneous primitive pair of the
progression has first coordinate
$$
              a= a^*(u)\prod_{p\in\mathcal B}p^{-\eta_p J/4}.
\tag{7}
$$
To prove this, the original pair before dividing by $2^{\gamma J/4}$
is the homogeneous pair $F_{|m|}(1,0)$ of
[the pivot argument](quartet-digit.md). Its ratio is $q/a$.
Outside $\mathcal B$ and 2, the pivot at a singleton gives local
primitivity. At 2, (4) and (6) prove primitivity of the adjusted pair.
We check the valuations at $p\in\mathcal B$.

Relabel so $p\mid b,d-c$ and $\alpha=v_p(b),\ \beta=v_p(d-c)$.
Translate the abscissa to $X=x+bc$ and write
$u_0=b(d-c),v_0=c(d-b),l=\alpha+\beta$. The equation is
$Y^2=X(X+u_0)(X+v_0)$ with $v_p(u_0)=l$ and $v_p(v_0)=0$.
For any nontorsion point put $r=\min(l,\max(0,v_p(X)))$.
Under duplication the minimum valuation of the two division coordinates
at a locally primitive input is $2r$, and the new $r$ is
$2\min(r,l-r)$. Indeed for $0<v_p(X)<l$ the denominator has valuation
$2r$ and the numerator $(X^2-u_0v_0)^2$ has valuation
$2\min(2r,l)$ unless $2r=l$, in which case it is at least $2l$.
For $v_p(X)\ge l$ the numerator has valuation $2l$ and the denominator
has valuation at least $2l$. At $v_p(X)\le0$ the homogeneous numerator
is a unit. The function of local cancellation from
[Section 5.1](quartet-digit.md) is consequently
$$
                     \xi(r)=\frac{r(2l-r)}{2l} .
$$
It satisfies $4\xi(r)=2r+\xi(2\min(r,l-r))$, which determines it uniquely
among bounded functions.

The abscissa of $T$ on this model is $bc$, of valuation $\alpha$.
That of $P$ is $bc(1+dq/a)$ and has the same valuation when $p\mid q$.
If $\alpha=\beta$, the duplication rule puts $X([4]T)$ at valuation
at most zero. This remains true for $R=[4u]T$, since the smooth
reduction locus is a subgroup and the singular reduction has $X=0$.
For $X_1=X(T),X_2=X(R)$, addition gives
$$
 X(T+R)X(T-R)=\frac{(X_1X_2-u_0v_0)^2}{(X_1-X_2)^2}.
$$
This has valuation $2\alpha$. Each abscissa on the left has valuation
at least $\alpha$ by the sum and difference formulas, whose numerators
over $(X_1-X_2)^2$ are
$(X_1+X_2)(X_1X_2+u_0v_0)+2(u_0+v_0)X_1X_2\mp2Y(T)Y(R)$.
Thus $v_p(X(P))=\alpha$ in this case too. In either case $p\nmid a$
because $1+dq/a$ is a unit and $p\nmid d$.

The cancellation in $D_{|m|}(T)$ is now $J\xi(\alpha)$, by the
commutation with powers of two in Section 5.1 of the preceding note.
The abscissa of $P$ is integral at $p$, so this is $v_p(W_m^2)$.
Subtract $J\alpha/2$ for the power of $\Delta$. The remaining common
valuation is $\eta_p J/4$ as claimed. In particular this is an integer
at the actual multiplier. The first coordinates are positive, proving (7).

Since $\eta_p\in\mathbb Z_2$ and $8\mid J$, each of these integer
exponents is even. Take the 2-adic logarithm in (6) and (7), divide by
eight, and use $J/8=u+2u^2$. This gives
$$
 \frac{\log a}{8}\equiv -uk+u(u+1)f\pmod{2^{4+v_2(u)}} .
$$
Now (5) gives (2).


## 5. A five-position example

Suppose that a progression has squares at $0,5,6,13,22$.
The gcd of its constant and step is a square because a prime occurring
to odd order in that gcd would force all five indices to be congruent
modulo that prime. Divide it out. If the step were odd, the two positions
$0,6$ would give values differing by two modulo four, impossible for
squares. With even step the roots are odd, so positions $0,5$ force
$8\mid q$.

Take the two quartets $(0,5,6,13)$ and $(0,5,13,22)$. On translating
the abscissa to $X=x+bc$ the pairs $(u_0,v_0)$ are $(35,48)$ and
$(45,221)$ respectively. Here are small certificates for the
[rank-one test](rank-window.md). Let $D_1,D_2$ be the points of order
two at $X=0,-u_0$, respectively. In either case these points and $T$
give three independent global Kummer images. For the first curve their
localizations span the local Kummer images at $2,3,5,13$. At $7$ add
the point with abscissa $3$. For the second curve they span the images
at $2,3,5,13,17$. At $11$ add the point with abscissa $1$. These extra
points exist over the indicated local fields. Including the sign test
at infinity leaves just eight pairs of global squareclasses for each
curve. The [example verifier](../tests/check_profile.py) exhausts the
$2^{12}$ and $2^{14}$ possibilities respectively. The good reductions
at 17 on the first curve and 7 on the second have 16 and 8 points.
The largest square divisors of $|\Delta_i|$ at positions $0,5$ are
$1,4$ for each quartet, less than their distance. Thus the saturation
test applies, giving $P=[m]T$ for some odd multiplier on each curve.

Neither quartet has an odd prime with two pairs. The data in (2) are

| $(b,c,d)$ | $S$ | $U$ | $V$ | $\gamma$ | $E$ | $k\bmod16$ | $f\bmod16$ | $(t_*/8)L(t_*)\bmod16$ |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $(5,6,13)$ | 24 | 116 | $-336$ | 2 | 3 | 5 | 0 | 13 |
| $(5,13,22)$ | 40 | 244 | $-1680$ | 2 | 3 | 13 | 8 | 1 |

Since $8\mid t$, we have $L(t)\equiv1\bmod16$ on each curve.
Modulo eight the first quartet forces $-(\log a)/t\equiv-5/13\equiv7$.
The second forces $-(\log a)/t\equiv-13\equiv3$.
These are incompatible. Translation and dilation of the five positions
preserve the conclusion by taking a subprogression.
