# Three occurrences of a short gap in a progression of squares

**Unconditional, restricted bound.** Suppose $A>0$, $(A,q)=1$, $q\ge151$, and
$A+qn$ is a square at at least $r$ indices $0\le n\le M$, where
$M\ge65536$ and $r^2\ge 5M/2$. Then
$$
 A < 2q^{11/9} M.
$$
This bounds the first term, not the common difference. It neither computes the constant in Theorem B nor resolves Strong Rudin.

## Three starts are forced

Set $h=\lceil8M/r\rceil$. Then $h\le6\sqrt M\le M/32$, since $8\sqrt{2/5}+1/256<6$, and $rh\ge8M$. For $1\le d<h$ let $r_d$ count pairs of hit indices separated by $d$. In windows of $h$ integer positions with start $-h+1,\ldots,M$, every hit occurs in $h$ windows and every pair at gap $d<h$ occurs in $h-d$ of them. Cauchy–Schwarz gives
$$
  2\sum_{d<h}(h-d)r_d/h^2
 \ge r^2/(M+h)-r/h
 \ge (5/2)(32/33-1/8)>2.
$$
If all $r_d\le2$ then the left side is at most $2(h-1)/h<2$. Thus some $d<h$ has three starts.

Write $U>V>W>0$ for the root increments at the three starts in increasing order, and $s=U-V, t=U-W$. The increments are distinct because the square-root function is strictly concave. Its second derivative on the window has magnitude at most $q^2/(4A^{3/2})$. Consequently
$$
 0<s<t\le B:= q^2dM/(4A^{3/2})\le (3/2)q^2M^{3/2}/A^{3/2}.
$$

## A resultant for a common gap

For any odd $p^e\Vert q$, every root of $A$ is congruent to $r_p$ or $-r_p$ modulo $p^e$, with $r_p$ a unit. Thus all increments modulo $p^e$ are in ${0,\pm2r_p}$. For $2^e\Vert q$ the analogous statement holds modulo $2^{e-1}$ (for $e\le1$ this imposes no condition). Indeed, for odd $x,r_2$ one of $x-r_2,x+r_2$ has valuation exactly one, except a zero difference which makes the claim immediate.

For any three residues $U,V,W$ in ${0,R,-R}$, either two coincide, or $s+t, 2s-t, s-2t$ contains a zero: if $U=0$, then $s+t=0$; otherwise the two nonzero difference labels are $\pm R$ and $\pm2R$ of the same sign. Hence
$$
 q/\gcd(q,2)\mid st(s-t)(s+t)(2s-t)(s-2t).
$$
If the three positive increments are not in arithmetic progression the product is nonzero, and $q\le16B^6$ by $0<s<t\le B$. Under $A\ge2q^{11/9}M$, however,
$$
  16 B^6/q \le 16(3/2)^6/2^9<1.
$$
So under that hypothesis the three increments must be $V+s,V,V-s$.

## A sharper divisibility in the arithmetic case

In this case $q\mid 6 V s$, as follows prime by prime.

* At an odd prime power, either the step is zero, or the three residues are distinct, since 2 is invertible there. If distinct and the middle residue is nonzero, being the average of the other two forces $3(2r_p)=0$ modulo the prime power. This is possible only for $p^e=3$. Every other prime power therefore divides $s$ or $V$.
* At 2 all increments and $s$ are even. For $e\ge5$, divide by 2 and use the residue set ${0,\pm r_2}$ modulo $2^{e-2}$. A nonzero step cannot give equal endpoints: this would require a step of valuation $e-3\ge2$, while all nonzero differences of these three residues have valuation at most one. With three distinct residues the middle must be zero because $3r_2$ is odd. Thus $2^{e-2}\mid(V/2)(s/2)$. At $e=4$, in the reduced modulo-4 set ${0,1,-1}$, an odd step requires an even middle $otherwise one endpoint would be 2$; an even step already suffices. At $e\le3$, the evenness of $V,s$ and the factor 2 in 6 suffice.

As $V\le qd/(2\sqrt A)$, this gives
$q\le6Vs\le (3/4)q^3d^2M/A^2$. In particular
$A\le (\sqrt3/2)qd\sqrt M<6qM$, whereas $q\ge151$ implies
$2q^{11/9}M>6qM$. This contradiction proves the bound.

The small modular calculations and numerical inequalities are also exercised by
[`three_window_curvatures.py`]$../verification/three_window_curvatures.py$.
The local enumerations are checks, not assumptions in the proof.
