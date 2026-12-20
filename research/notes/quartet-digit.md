# Binary congruences forced by a rank-one quartet

This note gives a restriction on a single progression, independent of the
size of its common difference. It uses odd multiplication on an elliptic
curve and a congruence for its division polynomials at $2$.

## Statement

Let $a+qn$ be a progression with $(a,q)=1$, $q\ne0$, $24\mid q$. Suppose
four indices $n_i$ give nonzero squares $x_i^2$. Assume the following
conditions on the quartet.

1. Three indices have one parity and the fourth, denoted $n_0$, the other.
2. For every odd prime $\ell$, at least one of the four indices is alone in
   its residue class modulo $\ell$.
3. No prime $\ell\ge5$ divides two of the four roots. A sufficient condition
   on the indices alone is that no difference is divisible by $\ell^2$
   for any $\ell\ge5$.

Write $d_i=n_i-n_0$ for $1\le i\le3$, $\Delta=d_1d_2d_3$, $e_i=\Delta/d_i$.
Use

$$
 E:\ y^2=f(x)=\prod_{i=1}^3(x+e_i)=x^3+A x^2+B x+C,\qquad
 T=(0,\Delta).
$$

Assume $E(\mathbb Q)$ has rank one and the classes of $T$ and two
independent rational points of order two are linearly independent in
$E(\mathbb Q)/2E(\mathbb Q)$. These hypotheses can be certified by a
2-descent. Then

$$
\boxed{\ v_2(a+qn_0-1)=v_2(q).\ }
\tag{1}
$$

In particular, $(1-a)/q$ is a $2$-adic integer congruent to the **majority**
parity. Two quartets forcing different digits rule out the progression.
The rank and independence conditions concern the indices alone.
Section 4 sharpens this to four binary digits. Section 5 allows some
additional distributions at odd primes. The [exact checks](../tests/check_digit.py)
compare these congruences with the group law and division recurrences.

Here is a version allowing a common dilation. Write $n_i=b+g m_i$ with
$g>0$ and $(a+qb,g)=1$. Apply (1) to $a+qb+qg m$ if the conditions hold
for $m_i$. With $h=v_2(g)$ and $n_0=b+g m_0$ it gives

$$
 (1-a)/q\equiv n_0+2^h\pmod{2^{h+1}}.
 \tag{2}
$$

It suffices for the coprimality that the odd part of $g$ be squarefree
away from $3$. Indeed a common prime divisor would divide all four
roots, so its square would divide all original differences. In this last
criterion take $g$ to be the gcd of the differences.

## 1. The odd-multiple relation

The point

$$
 P=\left(\frac{\Delta q}{x_0^2},
          \frac{\Delta x_1x_2x_3}{x_0^3}\right)
$$

lies on $E$ since $x(P)+e_i=e_i x_i^2/x_0^2$. Choose the sign of $P$
such that $y(P)\equiv\Delta\bmod4$. The full 2-descent map sends a point
away from the roots to the squareclasses of its three factors $x+e_i$,
and its kernel is $2E(\mathbb Q)$. Thus $P-T\in2E(\mathbb Q)$.

The independence hypothesis implies that the 2-primary torsion is exactly
$E[2]$ (a point of order four would give a nonzero class of order two
vanishing modulo doubles). It also implies that $T$ has odd coefficient
on a generator of the free quotient. Hence there are odd integers $s,m$,
with $s>0$, such that

$$
[s]P=[m]T.
\tag{3}
$$

In detail, in a splitting of the Mordell–Weil group the free coefficients
of $T,P$ are both odd and their 2-primary components are equal. Cross
multiply the free coefficients and multiply both integers by the order of
the odd torsion.

Put $e=v_2(q)\ge3$. Then $v_2(x(P))=e$ and the slope of the line joining
$P$ to $-T$ has valuation $1-e$. Therefore $x(P-T)$ has valuation
$-2(e-1)$. Write $z=-x/y$ for the formal parameter at the identity.
Thus $v_2(z(P-T))=e-1$. The formal group on $2\mathbb Z_2$ preserves
this valuation under multiplication by an odd integer and increases it by
one under doubling. Indeed the inverse sends $z$ to $-z$, so the doubling
series is $2z+O(z^3)$ with integral coefficients. Also
$x(2T)=B^2/(4C)-A$ has valuation $-2$ since $A,B,C$ are odd. Consequently
$v_2(z([k]T))=v_2(k)$ for every nonzero even $k$. Applying (3) to $P-T$
gives

$$
 v_2(m-s)=e-1 .
\tag{4}
$$

In particular $m=s$ is impossible because the formal parameter of
$[s](P-T)$ is nonzero.

## 2. A primitive homogeneous lift

Let $\psi_j,\phi_j=x\psi_j^2-\psi_{j-1}\psi_{j+1}$ be the usual
division polynomials. Write $D_j(X,Z)$ for the degree-$j^2$ homogenization
of $(\phi_j,\psi_j^2)$ in $x$ for $j>0$, so $D_j(1,0)=(1,0)$.
The first entry is monic in $X$. We use the standard division polynomial
identities (for example
[Silverman, *The Arithmetic of Elliptic Curves*, Exercise III.3.7](https://www.math.ens.psl.eu/~obenoist/refs/Silverman.pdf)).

For each pivot $n_i$ define

$$
 \Delta_i=\prod_{k\ne i}(n_k-n_i),\qquad
 L_i(u,v)=(\Delta_i v,u+n_i v).
$$

In particular $\Delta_0=\Delta$. Use the corresponding cubic model for
$D_{j,i}$, and for odd $j>0$ form the homogeneous pair

$$
 F_j=\Delta_i^{-(j^2-1)/2}\ L_i^{-1}\circ D_{j,i}\circ L_i.
\tag{5}
$$

**Claim.** This is independent of the pivot, including its scalar.
Projectively the four maps are odd multiplication on the quotient of
$Y^2=\prod(u+n_i)$ by the hyperelliptic involution, using a branch point
as origin. In fact $x=\Delta_i/(u+n_i)$,
$y=\Delta_i Y/(u+n_i)^2$. Changing the origin to another branch point
translates by a point of order two, which has no effect on odd
multiplication. Hence the pairs are proportional since both entries have
no common factor over $\mathbb Q$.

To check the scalar, let $B_k=(-n_k,1)$. For pivot $k$, (5) at $B_k$
equals $\Delta_k^{(j^2-1)/2}B_k$. For $i\ne k$ the argument of
$D_{j,i}$ is $(n_i-n_k)(r,1)$ for a root $r$ of $f_i$.
At a root of a monic cubic,
$\psi_j(r)^2=f_i'(r)^{(j^2-1)/2}$ for odd $j$. This follows from
$\psi_1=1$, $\psi_3(r)=-f_i'(r)^2$, vanishing of the even division
polynomials there and the recurrence
$\psi_{2l+1}=\psi_{l+2}\psi_l^3-\psi_{l-1}\psi_{l+1}^3$.
Here

$$
 (n_i-n_k)^2 f_i'(r)=-\Delta_i\Delta_k .
$$

Substitution into (5) gives the same answer because $(j^2-1)/2$ is even.
This proves the claim.

For every prime $\ell$ choose a pivot alone in its residue class. Then
$\Delta_i$ is a local unit and $L_i$ is invertible over $\mathbb Z_\ell$.
The pairs $F_j(a,q)$ and $F_j(1,0)$ are primitive over $\mathbb Z_\ell$.
To see this, if the argument of $D_{j,i}$ reduces to the point at infinity,
use monicity. Otherwise the point of the cubic has smooth reduction. For
odd $\ell$ a singularity at the first argument would require two of the
three factors $x+e_k$ to vanish modulo $\ell$, and thus two roots $x_k$
to be divisible by $\ell$. This is forbidden by condition 3 or by
$3\mid q$. For the second argument the three factors are units. At $2$
both arguments give $x\equiv0$ and $f'_i(x)\equiv1$. The noncancellation
of $\phi_j,\psi_j^2$ at a smooth affine point is
[Ayad's theorem, as stated in Mahé, Theorem 2.2.1](https://arxiv.org/pdf/1002.4202#page=7).

We have thus proved primitivity over $\mathbb Z$ at both arguments.
Equation (3) now gives the exact pair equality
$F_s(a,q)=\pm F_{|m|}(1,0)$. Take the second coordinate after $L_0$.
All displayed factors are 2-adic units and the sign must be positive
because the two sides are rational squares. We obtain

$$
 (a+qn_0)^{s^2}\psi_s(P)^2
 = \Delta^{(s^2-m^2)/2}\psi_m(T)^2 .
\tag{6}
$$

## 3. The division-polynomial congruence

Write $W_j=\psi_j(T)$ with the signed convention $W_{-j}=-W_j$.
For odd $j$ this is odd. For even nonzero $j$, $v_2(W_j)=v_2(j)$.
Indeed $T$ is smooth at $2$, and the reduction group of the smooth
locus of $y^2=(x+1)^3$ over $\mathbb F_2$ has two points.
Odd multiples of $T$ have affine reduction, and even multiples reduce to
the identity with the valuations computed in Section 1. Noncancellation
gives the assertions. In addition

$$
x([j]T)\equiv0\pmod4\quad (j\text{ odd}).
$$

For example $[j]T=T+R$ with $z(R)\in2\mathbb Z_2$, and the expansion
of the $x$ coordinate at $T$ under translation is
$x(T+R)=2y(T)z(R)+O(z(R)^2)$ with integral coefficients.

The duplication polynomial is

$$
 \phi_2(X,Z)=X^4-2B X^2Z^2-8C XZ^3+(B^2-4AC)Z^4 .
$$

Thus $\phi_2(T)=B^2-4AC\equiv5\bmod8$. For $k\ge1$ we have

$$
 \phi_{2^k}(T)\equiv1\pmod {2^{2k}} .
$$

Indeed compose $D_2$ with $D_{2^k}$, using monicity for the scalar.
The second input has valuation $2k$, the fourth power of the first is
$1\bmod 2^{2k+2}$, and the other terms are divisible by $2^{4k+1}$.

For odd $j$ and $h=2^k$ the addition identity gives

$$
 W_{j+2h}W_j
 =W_{j+h}^2\big(\phi_h(T)-x([j+h]T)W_h^2\big).
\tag{7}
$$

At $h=2$ this shows $W_{j+4}/W_j\equiv5\bmod8$. If $k\ge2$,
the parenthesis is $1\bmod 2^{k+2}$. By induction on $k\ge2$,

$$
 \frac{W_{j+2^k}}{W_j}\equiv1+2^k\pmod{2^{k+1}}.
$$

In the induction step the ratio from the preceding step is squared
in (7). Multiplying over an odd number of these steps in either direction
and using (4) yields

$$
 v_2(W_m^2/W_s^2-1)=e .
$$

Finally $\psi_s$ is an integral polynomial in $x$ for odd $s$, so
$\psi_s(P)^2\equiv W_s^2\bmod 2^{e+1}$. Since $v_2(m+s)=1$, the exponent
of $\Delta$ in (6) has valuation $e-1$, giving
$\Delta^{(s^2-m^2)/2}\equiv1\bmod 2^{e+1}$. Equation (6) implies
$v_2((a+qn_0)^{s^2}-1)=e$. The power $s^2$ is odd, proving (1).

## 4. Four binary digits

We now sharpen (1) without adding any hypotheses. The restriction
depends on the three odd differences $d_1,d_2,d_3$ from the singleton
$n_0$. With $A,B,C,\Delta$ as above, put

$$
 S=d_1+d_2+d_3,\quad U=4A-S^2,\quad V=SU-8\Delta,\quad
 \nu=(U^2-1)/8,\qquad r=\nu/V.
$$

Here $A=\sum_{i<j}d_i d_j$, $B=\Delta S$, $C=\Delta^2$, $A\equiv3\bmod4$, and
$S\Delta\equiv-1\bmod4$, by considering the odd residues modulo four.
Hence $U\equiv3\bmod8$, and $\nu,V,r$ are 2-adic units.

**Four-digit condition.** Under the hypotheses of (1),

$$
 \boxed{\quad \frac{1-a}{q}\equiv n_0+r\pmod{16} . \quad}
 \tag{8}
$$

The congruence holds even modulo $32$ when $v_2(q)=3$.
For a dilation $n_i=b+g m_i$ as in (2), compute $r$ using the
$m_i$. The new right side is $n_0+gr$, and the modulus is
$2^{4+v_2(g)}$. These conditions apply to any size of step.

### 4.1. Odd multiples of the point at infinity

Use the translated indices, so $n_0=0$ in the following calculation.
For odd integers $j$, let $(a_j,q_j)=F_{|j|}(1,0)$ and $L_j=a_j+r q_j$.
Thus $L_{-j}=L_j$ and

$$
 a_j=\frac{W_j^2}{\Delta^{(j^2-1)/2}},\qquad
 q_j=-\frac{W_{j-1}W_{j+1}}{\Delta^{(j^2+1)/2}}.
$$

For $j\equiv1\bmod4$, $j\ne1$, we have
$v_2(q_j)=v_2(j-1)+1$ by Section 3. In particular $a_j,L_j$ are odd
and $x([j]T)=\Delta q_j/a_j$ belongs to $8\mathbb Z_2$ for all odd $j$.

The choice of $r$ ensures $L_3=1$ exactly and $L_5\equiv1\bmod256$.
Here are the computations. Put $G=-U^3+32\Delta V$. The division
polynomials give

$$
 \begin{split}
 W_3&=\Delta^2 U,\qquad W_4=4\Delta^4 V,\qquad
 W_5=\Delta^6G,\qquad W_6=2\Delta^9 U(G-4V^2),\\
 L_3&=U^2-8rV=1,\qquad L_5=G^2-8rVU(G-4V^2).
 \end{split}
$$

Using $rV=\nu$, expand and use $U^2=1+8\nu$. This gives

$$
 \frac{L_5-L_3}{16}\equiv
 U^2(\nu+4\nu^2)-4\Delta V U^3+\nu(1+8\nu+2U)\pmod{16}.
$$

Indeed $V^2\equiv1\bmod8$. The middle term is $4\bmod16$ because
$\Delta V U^3\equiv\Delta S\equiv-1\bmod4$. The last factor in
parentheses is $-1\bmod16$. Thus the residue is
$12\nu^2+4=0\bmod16$.

### 4.2. A second difference for the homogeneous coordinate

For $h=2^k$, $k\ge2$ and odd $j$, we claim

$$
 L_{j+h} L_{j-h}\equiv L_j^2\pmod{2^{2k+4}}.
 \tag{9}
$$

Write $\Phi_h=\phi_h(T)$, $t_h=W_h^2/\Phi_h$, $z=x([j]T)$ and
$c=r/\Delta$. Then $\Phi_h$ is odd and $v_2(t_h)=2k$. By (7) and the
addition formulas with the two signs, the ratio $L_{j+h} L_{j-h}/L_j^2$
equals $G_h(z)$ where, with $t=t_h$,

$$
\begin{aligned}
 G_h(z)=\frac{\Delta^{-h^2}\Phi_h^2}{(1+cz)^2}
 \big[&(1-zt)^2\\
   &+2c((z+Bt)(1+zt)+2Azt+2Ct^2)\\
   &+c^2((z-Bt)^2-4Ct(1+zt+At))\big].
\end{aligned}
$$

For example the coefficient of $c^2$ before division by $(1+cz)^2$
comes from the product of the two translated abscissae, multiplied
by $(1-zt)^2$. The constant in $t$ in the brackets is $(1+cz)^2$.
The coefficient of $t$ is even. Since $8\mid z$, replacing $z$
by zero changes $G_h(z)$ by a multiple of $2^{2k+4}$. It remains to
treat

$$
 G_h(0)=\Delta^{-h^2}\Phi_h^2
  \left(1+2(cB-2c^2 C)t_h+
             (4cC+c^2(B^2-4AC))t_h^2\right).
$$

For $h=4$ this is $L_5 L_3/L_1^2\equiv1\bmod256$.
By duplication,

$$
 \begin{aligned}
 \Phi_{2h}&=\Phi_h^4 E(t_h),\\
 t_{2h}&=4t_h(1+At_h+Bt_h^2+Ct_h^3)/E(t_h),\\
 E(t)&=1-2Bt^2-8Ct^3+(B^2-4AC)t^4 .
 \end{aligned}
$$

In particular $E(t_h)^2\equiv1$ and $t_{2h}\equiv4t_h$ modulo
$2^{4k+2}$. The formula at zero gives
$G_{2h}(0)\equiv G_h(0)^4\bmod2^{4k+2}$, since the linear coefficient
inside the parentheses is even. Now $4k+2\ge 2(k+1)+4$ for $k\ge2$,
and taking the fourth power adds at least two powers of two to the
congruence to one. This proves (9).

In particular, on $j=1+lh$ the successive ratios $L_{j+h}/L_j$ are
constant modulo $2^{2k+4}$. Starting with $L_1=1$ and $L_5\equiv1\bmod256$,
we obtain by doubling $h$ that

$$
 L_{1+2^k}\equiv1\bmod 2^{k+5}\qquad(k\ge2).
$$

Indeed $L_{1+2h}\equiv L_{1+h}^2\bmod 2^{2k+4}$ and $2k+4\ge k+6$.
Using the successive ratios again, the same congruence holds with
$1+2^k$ replaced by $1+l2^k$ for every integer $l$. For $k=2$ we
have the stronger modulus $256$. This proves (8) for the odd multiples,
including the stronger condition when $v_2(q_j)=3$.

### 4.3. Passing to an odd quotient of multiples

The argument also works when $T$ has odd index on the free part.
In the translated coordinates write $a'=a+qn_0$. Section 2 gives the
exact equality $F_s(a',q)=F_{|m|}(1,0)$ for odd $s>0,m$. The lifts
satisfy $F_s\circ F_j=F_{sj}$ for positive odd $j$, by the composition
identity for the monic division pairs and the exponent in (5).

The map $j\mapsto F_{|j|}(1,0)$ on odd integers is continuous in the
2-adic metric. For the first coordinate use the congruence for
$W_{j+2^k}/W_j$ in Section 3 and the odd unit $\Delta$. For the second,
use $q_j/a_j=x([j]T)/\Delta$ and $[2^k]T\to O$ in the formal group.
Take positive odd integers $j_l$ with $sj_l\to m$ in $\mathbb Z_2$.
Every accumulation point of $F_{j_l}(1,0)$ lies in the residue class
of $(1,0)$ and maps under $F_s$ to $F_s(a',q)$.

On this residue class $F_s$ is injective over $\mathbb Z_2$. In local
coordinates $(a',t=q/a')$ the first output coordinate is
$(a')^{s^2}\psi_s(\Delta t)^2/\Delta^{(s^2-1)/2}$ and the new ratio
is $x([s]P)/\Delta$, $x(P)=\Delta t$. The derivative of the first
coordinate in $a'$ is odd at $(1,0)$. The ratio depends only on $t$,
and its derivative there is $s\,y([s]T)/y(T)$ by invariance of $dx/(2y)$.
This too is odd, since both points reduce to the smooth point $(0,1)$.
All denominators are units on the residue class. Successive lifting
modulo powers of two proves injectivity. Hence $F_{j_l}(1,0)\to(a',q)$
by compactness. Passing to the limit proves (8), as $q\ne0$.

**A useful relaxation.** When the [saturation test](rank-window.md)
establishes $P=[m]T$ directly, condition 3 above can be omitted. In
fact $F_{|m|}(1,0)$ is already primitive by the singleton pivots applied
only at $(1,0)$, so equality with the primitive pair $(a',q)$ up to sign
is automatic. The sign is positive since $a'>0$ and $a_m>0$.


## 5. Two pairs modulo an odd prime

Here we give a variant of (8) when the singleton condition fails.
Keep the parity condition, assume the quartet is primitive (the gcd of
its differences is one), and assume $P=[m]T$ for an odd integer $m$.
The saturation and rank tests in [the computation note](rank-window.md)
suffice for this assumption.

Let $\mathcal B$ be the set of odd primes at which there is no singleton
residue class. At each $p\in\mathcal B$ the distribution is two pairs.
Assume that **each** of the two differences within these pairs has
valuation one. There is no condition on the other odd primes. Set

$$
 D=\prod_{p\in\mathcal B}p,\qquad w=\frac{D^2-1}8 .
$$

Then the following congruence holds in $\mathbb Z_2$:

$$
 \boxed{\quad \frac{1-a}{q}
   \equiv n_0+\frac{\nu-w+4w^2}{V} + w^2\,\frac q2
                                  \pmod{16} . \quad}
 \tag{10}
$$

In particular, all qualifying quartets must give the **same residue
modulo four**, and those with $w$ of the same parity must agree modulo
sixteen on the term $n_0+(\nu-w+4w^2)/V$. For $w$ even the last term
vanishes, since $8\mid q$. For $w$ odd the last term is $q/2$ modulo
sixteen. No bound on the height of the progression is used.

### 5.1. The correction at a pair of pairs

For simplicity translate the singleton at two to zero, writing
$a'=a+qn_0$. With $J=m^2-1$, we claim

$$
                     (a_m,q_m)=D^{J/4}(a',q).
 \tag{11}
$$

At every prime outside $\mathcal B$, Section 2 gives local primitivity
of $F_{|m|}(1,0)$. At $p\in\mathcal B$, relabel the other three
positions as $b,c,d$ with $p\mid b,c-d$. Thus
$v_p(b)=v_p(c-d)=1$. No square at the four positions is divisible by
$p$. Indeed if $p$ divided a root then $p\nmid q$ and its partner's
root would be divisible too, forcing $p^2$ to divide their difference
of indices.

Use the translated model $y^2=x(x+u)(x+v)$ with $u=b(d-c)$,
$v=c(d-b)$, so $v_p(u)=2$ and $v_p(v)=0$. Both $x(T)=bc$ and
$x(P)=bc(1+dq/a')$ have valuation one. The integer change of abscissa
does not change the local common factor of a homogeneous division pair
(the conjugate pair is still monic at infinity).

For a primitive local input $(X,Z)$ let $c_j$ be the minimum valuation
of the two outputs under the division pair $D_j$ on this model. Write

$$
 \xi(R)=\lim_{k\to\infty}4^{-k} c_{2^k}(R)
       =\sum_{k\ge0}4^{-k-1}c_2([2^k]R).
$$

For fixed $j$, the quantity $c_j$ is bounded on primitive inputs by
compactness and the absence of common zeros. The series converges and
the two expressions coincide by homogeneity. Commuting $D_{2^k}$ with
$D_{|m|}$ and dividing valuations by $4^k$ gives

$$
 c_{|m|}(T)=m^2 \xi(T)-\xi([m]T).
$$

For an abscissa of valuation one, the pair
$((x^2-uv)^2,4x(x+u)(x+v))$ has minimum valuation two and its quotient
has valuation at least two. At valuation at least two the minimum is
four and the quotient has valuation at most zero. At valuation at most
zero use the primitive homogeneous form of that pair. The first entry
is a unit and the valuation of the quotient stays nonpositive.
The points used here are nontorsion. Hence $\xi(T)=\xi(P)=2/4+4/16=3/4$.
Since $x(P)$ is integral, $v_p(W_m^2)=3J/4$.
Dividing by $\Delta^{J/2}$ leaves valuation $J/4$ in $a_m$.
This proves (11) since $p\nmid a'$, the pairs are proportional and
their first entries are positive.

### 5.2. The normalized step of an odd multiple

We show that for $m$ odd with $|m|>1$,

$$
                  \frac{q_m}{m^2-1}\equiv -V\pmod{16}.
 \tag{12}
$$

Scale the coordinates of $[2]T$ by $(4,8)$ to obtain
$R=(-U,V)$ on the model with coefficients $(4A,16B,64C)$.
By composition and the weight $j^2-1$ of $\psi_j$ under scaling,
$\psi_j(R)=W_{2j}/(2\Delta^{j^2})$. We need the following two facts.

* For odd $j$, $\psi_j(R)\equiv j\bmod16$.
* For even $j\ne0$, $\psi_j(R)/j\equiv V\bmod16$.

Here are details, taking positive $j$ since the signed extension preserves
the claims. For an integral point $(x,y)$ with odd coordinates on a
model $y^2=x^3+a_2x^2+a_4x+a_6$, where $4\mid a_2$ and $16\mid a_4,a_6$,
double the point and scale the result by $((2y)^2,(2y)^3)$. This gives
integral coordinates $X,Y$ on a new model with all three coefficients
divisible by $16$. The doubling formulas give

$$
 \begin{split}
 X&\equiv x^4\equiv1\bmod16,\\
 Y&=-8y^4+(3x^2+2a_2x+a_4)(4y^2x-X)
     \equiv x^6+6a_2x^5\bmod16.
 \end{split}
$$

For the initial point $R$ this gives $Y\equiv1\bmod16$ since
$x^2\equiv9\bmod16$ and $a_2=4A$. Each repetition still has
$X\equiv Y\equiv1\bmod16$. At any of the successive points, including
$R$, write $z_j=\psi_j$ for odd $j$ and $z_j=\psi_j/(2y)$ for even
$j$. The first values modulo sixteen are
$z_1=z_2=1$, $z_3\equiv3$ by the cubic formula, and $z_4=2Y\equiv2$.
The division recurrences give $z_j\equiv j$ for odd $j$ and
$z_j\equiv j/2$ for even $j$ modulo sixteen, by induction. In the
odd recurrence the term with four even factors vanishes modulo sixteen,
and $(n+2)n^3-(n-1)(n+1)^3=2n+1$. The even recurrence is
$z_{2n}=z_n(z_{n+2}z_{n-1}^2-z_{n-2}z_{n+1}^2)$.

To divide by even indices without losing precision use the exact relation
$\psi_{2l}(x,y)=2y\,\psi_l(X,Y)$ with the new model on the right. Strip
all factors of two in this way. The factors from the second step onward
are $1\bmod16$ after division by two. This proves both facts. Finally
for $m>1$ odd put $j=(m-1)/2$. The formula for $q_m$ becomes
$-4\psi_j(R)\psi_{j+1}(R)$. Since $4j(j+1)=m^2-1$, (12) follows.

### 5.3. Combining the formulas

By Section 4, $(1-a_m)/q_m\equiv\nu/V\bmod16$. Set $l=J/8$.
The binomial expansion gives

$$
          \frac{D^{J/4}-1}{J}=\frac{(1+8w)^l-1}{8l}
             \equiv w+4(l-1)w^2\pmod{16}.
$$

Terms of index $i\ge3$ have valuation at least $3(i-1)-v_2(i)\ge4$.
By (11) and (12), $l\equiv-q/(8V)\bmod4$. Consequently

$$
 \frac{1-a'}q=\frac{D^{J/4}-a_m}{q_m}\equiv
  \frac{\nu-w+4w^2}{V}+\frac{w^2q}{2V^2}\pmod{16}.
$$

Now $V^2\equiv1\bmod8$. This proves (10).
