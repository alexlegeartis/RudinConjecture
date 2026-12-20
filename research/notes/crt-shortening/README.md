# An unconditional growing-step range for strong Rudin

**Theorem.** Fix $0<\delta<1/2$. For all sufficiently large $N$, with an effective threshold depending on $\delta$, any integer arithmetic progression of length $N$ with $0<|q|\le \exp(N^{1/2-\delta})$ has at most as many squares as $1+24n$, $0\le n<N$. The benchmark attains equality. No abc, Vojta or moving-form bound is used. This does not cover all steps for a given $N$.

## Shorten the CRT sign strings

Reverse the progression if necessary and first assume $q>0$ and $\gcd(a,q)=1$. Set $g=\gcd(2,q)$ and $Q=q/g$. If $k\ge2$ nonnegative roots occur, let $W>0$ be their span, so $W^2\le q(N-1)$: the product of the difference and the sum of the endpoint roots equals $q$ times their index gap. For each primary factor $p^e\parallel Q$, all roots lie in the two classes $\pm r_0\pmod{p^e}$ for a fixed unit root $r_0$. For an odd prime power this is the usual split of $r^2-r_0^2$ into relatively prime factors at $p$. At 2, the smaller of the two valuations is one if the factors are nonzero and both roots odd; thus modulus $2^{v_2(q)-1}$ suffices. If the two signs coincide, choose the same one consistently.

Give each sign coordinate weight $\log(p^e)$. Coordinates where two roots agree have product dividing their nonzero difference, at most $W$. Therefore each pair of sign strings has weighted Hamming distance at least $d=\log(Q/W)$.

Choose $s$ primary factors with product $M$ and keep the largest class of roots agreeing on those signs. Its cardinality $h$ is at least $k/2^s$. The remaining coordinate weight is $B=\log(Q/M)$. A coordinate separating classes of sizes $b$ and $h-b$ contributes $b(h-b)\log(p^e)$ to the total pair distance, so that total is at most $h^2B/4$. Comparing with $\binom h2d$ gives $(h-1)(2d-B)\le B$. If $M>gN$, then $2d-B=\log(QM/W^2)\ge\log(M/(gN))>0$. Hence
$$
k\le2^s\left(1+\frac{\log(Q/M)}{\log(M/(gN))}\right).
$$
This is a weighted Plotkin bound after fixing some CRT signs. In particular, if $Q$ has at least $s$ primary factors and $s!\ge4N^2$, then their product is at least $s!$ and $k\le2^s(1+\log q/\log(2N))$.

## Combine with the density of roots

Choose the smallest $s$ with $s!\ge4N^2$. If $Q$ has at least $s$ primary factors, the shortening estimate is $o(\sqrt N)$ uniformly over the stated range of $q$, since $2^s=N^{o(1)}$.

Otherwise the number $R_q(a)$ of roots modulo $q$ is at most $4\cdot2^s$. Counting each residue class in a root interval of length $W$ gives at most
$$
\frac{R_q(a)}{\sqrt q}\sqrt N+R_q(a)
$$
hits. For a primitive step other than 24, the density coefficient is at most $\sqrt{32/15}<\sqrt{8/3}$: the odd local factor at $p^e$ is at most $2/p^{e/2}$, so only $3^1$ increases the coefficient, and any $p\ge5$ contributes a factor at most $2/\sqrt5$. The local factor at 2 has maximum $\sqrt2$, attained at $2^3$; if $q$ is supported on 2 and 3 but differs from 24, the total coefficient is at most $\sqrt2$. At primitive step 24, a translate cannot beat the benchmark, by the [exact comparison of successive spans](../eventual-classification.md#3-exact-classification-of-the-translates). Counting positive roots congruent to 1 or 5 modulo 6 up to $\sqrt{24N-23}$ gives at least $\sqrt{8/3}\sqrt N-4$ benchmark hits. Thus the other steps are strictly worse once $N$ is large.

For the nonprimitive case, write $\gcd(a,q)=u^2v$ with $v$ squarefree. Divide the progression by $u^2$, writing it as $v(A+Bn)$ with $\gcd(A,B)=1$. A square requires $v\mid A+Bn$, and this selects at most one class modulo $v$: if there is any solution then $\gcd(B,v)=1$. Restrict to that class and divide by $v^2$. The new progression is primitive, has step $B\le q$, length at most $\lceil N/v\rceil$, and the same square count. Use the original $N,s$ in the shortening and error estimates. If $v\ge2$, the density term is at most $\sqrt{8/3}\sqrt{\lceil N/v\rceil}\le \sqrt{4/3}\sqrt N+\sqrt{8/3}$, also below the benchmark for large $N$.

For effectivity, when $\log_2N\ge(8/\delta)2^{32/\delta}$, put $s'=\lfloor(\delta/2)\log_2N\rfloor$. The last half of the factors in $s'!$ give $s'!\ge(s'/2)^{s'/2}\ge N^4$, so the chosen $s$ satisfies $2^s\le N^{\delta/2}$. The first branch is at most $N^{\delta/2}+N^{1/2-\delta/2}/\log(2N)$, and the sparse additive error is at most $4N^{\delta/2}$. These bounds and the two explicit density gaps above give a computable threshold, albeit not a practical one for checking the remaining region.

The supporting exact arithmetic replay checks 43,630 CRT shortening instances. It is not part of the proof.

## Spherical-code extension

**Theorem.** Fix any constant $0<c<1/\sqrt{24}$. For all sufficiently large $N$, the same conclusion holds for every $0<|q|\le \exp(c\sqrt N\log N)$. In particular, $c=1/5$ works. No unproved hypothesis is used. This is still a restricted-step theorem, not the full strong conjecture.

Use the primitive reduction already given, keeping $N$ as the original length and writing $q$ for the resulting positive step, which does not increase. Set $L=\log Q$ and $t=\omega(Q)$. If $L<N^{1/3}/2$, the shortening proof above with $\delta=1/6$ applies: $\log q=L+\log g\le N^{1/3}$ for large $N$. For a genuinely compressed progression, that proof uses the original $N$ in its errors and the shorter length in the density term.

Now suppose $L\ge N^{1/3}/2$. For a root with CRT signs $\sigma_i$, form the unit vector with coordinates $\sigma_i\sqrt{\log(p_i^{e_i})/L}$ in $\mathbb R^t$. The previous Hamming-distance bound gives, for distinct roots, inner product at most
$$
1-2\log(Q/W)/L=\log(W^2/Q)/L\le u:=\log(gN)/L.
$$
Here $u=o(1)$ uniformly, so the vectors are distinct; if there are fewer than two roots the result is immediate.

For $a>0$, set $f(x)=(x+a)^2(x-u)$. In the basis
$$
1,\quad x,\quad x^2-1/t,\quad x^3-3x/(t+2),
$$
the coefficients are
$$
f_0=(2a-u)/t-a^2u,\qquad
f_1=a^2-2au+3/(t+2),\qquad f_2=2a-u,\qquad f_3=1.
$$
Each basis polynomial evaluated on inner products gives a positive semidefinite matrix. For the quadratic use the Gram of $vv^\top-I/t$. For the cubic use the Gram of $v^{\otimes 3}-S(v)/(t+2)$, where $S(v)_{ijk}=v_i\delta_{jk}+v_j\delta_{ik}+v_k\delta_{ij}$. Indeed, for unit $v,w$, $\langle v^{\otimes3},S(w)\rangle=3\langle v,w\rangle$ and $\langle S(v),S(w)\rangle=3(t+2)\langle v,w\rangle$. If $f_0>0$ and the remaining coefficients are nonnegative, summing over the $k^2$ ordered pairs gives $f_0k^2\le kf(1)$ because off-diagonal terms are nonpositive. This is the degree-three spherical-code linear programming bound of [Delsarte, Goethals and Seidel](https://research.tue.nl/en/publications/spherical-codes-and-designs/), with the needed kernels proved here.

Since $Q\ge t!$, $L\ge t\log t-t+1$ and $t\le(1+o(1))L/\log L$ as $L\to\infty$. To see uniformity, for each fixed $\eta>0$ insert $(1+\eta)L/\log L$ into the increasing function $s\log s-s+1$; it exceeds $L$ for all sufficiently large $L$. There are two ranges.

- If $N^{1/3}/2\le L\le\sqrt N/\log N$, then $ut\le3+o(1)$ and $t=o(\sqrt N)$ uniformly. Use $a=1/4$. Then $tf_0\ge 5/16-o(1)$, $f_1,f_2$ are positive for large $N$, and $k=O(t)=o(\sqrt N)$.
- If $\sqrt N/\log N\le L\le c\sqrt N\log N$, then $\log L=(1/2+o(1))\log N$ uniformly and $ut\le2+o(1)$. Use $a=1/3$. Then $tf_0\ge4/9-o(1)$, $f_1,f_2$ are positive for large $N$, and $f(1)\le16/9$. Thus
  $$
  k\le(4+o(1))t\le(8c+o(1))\sqrt N.
  $$

In both ranges the count is strictly below the benchmark $\sqrt{8/3}\sqrt N-4$ for large $N$, since $8c<\sqrt{8/3}$. The benchmark itself attains the claimed maximum in the full restricted range. Natural logarithms are used throughout.
