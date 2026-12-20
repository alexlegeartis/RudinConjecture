# An exact check of Falsifiable abc over the rationals

[Van Frankenhuijsen's Conjecture 3.4](https://arxiv.org/pdf/2010.09493#page=10)
specializes to
$$
   \log c \ \le\ \log\operatorname{rad}(abc)+1+4\sqrt{\log c}
   \qquad(a+b=c,\ a,b>0,\ (a,b)=1).                 \tag{1}
$$
The variables are integers. Clearing denominators, moving the lone
term of opposite sign to the other side and removing a common factor
covers every nonzero rational triple. The height is $\log c$, and the
archimedean contribution to the radical is one. All logs are natural.
The [reduction to strong Rudin](falsifiable-abc.pdf) also uses nonrational
triples, so even (1) without a height limit would leave a further step.

**Computer-assisted result.** Inequality (1) holds whenever $c\le2^{80}$.

We give an exhaustive search for a violation with $c\le 2^H$.
The [program](../verification/falsifiable.cpp) tests a slightly larger
set using only integer arithmetic. A positive output is a candidate
requiring a separate comparison. An empty output certifies (1) in
the range tested.

## 1. A safe limit on the radical

For $h\le (2+\sqrt5)^2$ we have $h\le1+4\sqrt h$. This covers $c\le2^{25}$.
For larger $h$ the function $h-1-4\sqrt h$ is increasing. Thus if
$c\le 2^m$ and (1) fails, then
$$
       \operatorname{rad}(abc)<\frac{2^m}{\exp(1+4\sqrt{m\log2})}.
$$
For $m\ge26$ use the quotient and remainder
$$
  10^5+4\lfloor\sqrt{69314m\cdot10^5}\rfloor=69315 b+z,
  \qquad 0\le z<69315.
$$
Since $0.69314<\log 2<0.69315$, we have
$1+4\sqrt{m\log2}> b\log 2+z/10^5$. The bounds on $\log2$
follow, for example, by summing five terms of
$2\sum_{j\ge0}3^{-2j-1}/(2j+1)$ and bounding the tail by a geometric
series. Use $e^u\ge 1+u+u^2/2$ for $u\ge0$. This gives the integer bound
$$
 \operatorname{rad}(abc)\le M_m:=
 \left\lfloor\frac{2^{m-b}\cdot 2\cdot10^{10}}
                  {2\cdot10^{10}+2\cdot10^5z+z^2}\right\rfloor.
$$
Take $M_m=0$ for smaller $m$. The program verifies monotonicity on
the actual range. At $H=80$ the bound is $M_H=51\,709\,335\,171$.

## 2. Two numbers determine the third

Write $x,y,z'$ for the three numbers $a,b,c$ in order of increasing
radical, and $r,s,t$ for their radicals. Distinct terms are pairwise
coprime. Two equal radicals would therefore both be one, forcing
$a=b=1$ and $c=2$. In the range of interest
$$
  r<s<t,\qquad rs^2\le rst\le M_H .
$$
In particular $r\le3725$ and $s\le227396$ for $H=80$. We sieve for
squarefree integers, then loop over $s$ and $1\le r\le\min(s-1,M_H/s^2)$
with $(r,s)=1$. For each radical $r$ the recursion starts with $r$ and
multiplies by each prime dividing $r$ to every additional exponent
consistent with the bound $2^H$. Unique factorization makes the sorted
list exhaustive and free of repetitions. The same applies to $s$.

Use the bin $2^{k-1}<\max(x,y)\le 2^k$, which must have $k\ge25$
since $c>2^{25}$ and $c\le x+y$. This consists of two disjoint rectangles
of list entries. The first takes $x$ in the bin and $y\le 2^k$.
The second takes $y$ in the bin and $x\le 2^{k-1}$. There are only
two possibilities for the last term.

* If $z'=|x-y|$ then $c=\max(x,y)$ and $t\le\lfloor M_k/(rs)\rfloor$.
* If $z'=x+y$ then $c=x+y$. Use the same bound for $c\le 2^k$,
  and $\lfloor M_{\min(k+1,H)}/(rs)\rfloor$ otherwise. Discard $c>2^H$.

A bound less than $s$ is impossible. The loop may stop at the first
bin where even the larger bound is below $s$, proceeding downwards.
Denote by $T$ the applicable integer bound.

## 3. Deciding whether $\operatorname{rad}(z')\le T$

For a prime divisor $p$ strip every factor of $p$ and replace $T$ by
$\lfloor T/p\rfloor$ just once. The comparison remains equivalent.
The program first strips 2, 3 and 5, omitting primes dividing $rs$
because those cannot divide $x\pm y$. It also strips 7 through 23
before the last trial divisions.

Two optional hash tables reject most impossible values. The first
contains all $1\le n\le2^H$ coprime to 30 with radical at most 65534,
generated as in Section 2. Its threshold is $\operatorname{rad}(n)$.
The second contains all $2^{36}<n\le2^H$ coprime to the primes through
23 with radical at most $64\cdot65534$. Its threshold is
$\lceil\operatorname{rad}(n)/64\rceil$. Use a table only in its
stated range after the indicated primes have been stripped, comparing
against $T$ and $\lceil T/64\rceil$, respectively.

Each hash bucket stores the two lowest thresholds **with multiplicity**
and a signature of one input with the lowest threshold. Missing entries
have threshold 65535. A query passes if it reaches the second threshold,
or reaches the first and matches its signature. An eligible input always
passes, since below the second threshold it must be the unique first
input. Hash or signature collisions can increase work only. Every
surviving query goes to the exact arithmetic test.

For remaining odd primes through $\sqrt T$ in increasing order we test
divisibility and strip powers, decreasing $T$ as above. The sieve includes
all needed primes since $T\le M_H$. For an odd $p$, multiplication by
$p^{-1}$ modulo $2^{128}$ gives a value at most
$\lfloor(2^{128}-1)/p\rfloor$ exactly when the original input is
divisible by $p$. In that case the value is its ordinary quotient.
The code verifies each inverse, and all modular arithmetic uses unsigned
types. If the remaining number $n$ is at most $T$ it passes. Otherwise
all its prime divisors now exceed $\sqrt T$, so only a power of one
prime can pass. Equivalently it suffices to find *any* exact power
$n=u^j$ with $u\le T$ and $2\le j\le H$. The reverse implication holds
because $\operatorname{rad}(u^j)\le u$. GMP tests exact powers and
integer roots.

The calculation uses $H\le84$. The numerator for $M_m$ is less than
$2^{120}$ and $M_{84}<2^{40}$. A sum of two list entries is at most
$2^{85}$. The squarefree sieve ends below $2^{22}$, the products
$rs^2$ in the loops are at most $M_H$, and all the table thresholds
for inserted inputs are at most 65534. The timing output plays no
role in any decision.

## 4. Controls and reproduction

Run `make -C strong check-rational THREADS=16` at the repository root.
This uses C++17, GNU 128-bit unsigned integers, OpenMP and GMP.
The [arithmetic controls](../tests/check_rational.cpp) also run
separately with `make -C strong check-rational-small` under the
undefined behavior sanitizer. They check direct trial division through
300000, exact thresholds and one below on 100000 additional products,
prime powers including those crossing the 64-bit boundary, 9,378,491
list entries and two artificial positive cases with a relaxed bound.
For $H=80$ the GCC run with 16 threads inserted 1,994,102 and
17,466,989 inputs into its two tables. It recorded 5,969,805 groups,
1,235,841,586,839 pairs and zero candidates. Thus there are no violations
in the stated range.
