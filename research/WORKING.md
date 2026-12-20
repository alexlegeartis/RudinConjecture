# Current proof and formalization

The [preprint](../preprint/strong-rudin/strong-rudin.pdf) treats the two conjectures together. Review its spectral specialization, the dyadic coefficient estimate and the [two finite computations](verification/spectral.md). The [Lean plan](../lean/StrongRudin/README.md) lists every remaining formal hypothesis.

For a least failure of either conclusion one has $K>Q_{24}(N-1)$, so $N-1\le t_K$. Use the inclusive inequality throughout. The strict inequality in the archived material applies to a failure of the count alone.

<details>
<summary>Earlier working notes on the count problem</summary>

## Working on the all-length problem

The task is to exclude a **single** putative minimal counterexample. An asymptotic contradiction can rule out an infinite sequence and still leave a sporadic example. Track which quantifier an argument actually proves.

The [step bound](notes/strong-reductions.pdf) starts from the published result through 52, uses a computer-assisted elliptic curve argument for $13\le K<360$ and a determinant lower bound thereafter. It covers every length for $0<|q_0|\le10^{1816}$. Either of the explicit numerical height hypotheses in Theorem 2 would suffice to remove this restriction. These are stronger than the qualitative conjectures with unspecified constants.

The [calculation with primitive lists](notes/primitive-window.md) and [weighted determinant](notes/weighted-signs.pdf) give $K\ge53$, $\log q>15992\log 2$ if $K<500$, and $\log q>7220+8(K-500)$ thereafter. For the general problem see the [centered quartic model](notes/quartic.pdf#page=6), [successive fourth roots](notes/fourth-roots.pdf) and [prime ideal count](notes/factor-count.md).

[Van Frankenhuijsen’s Conjecture 3.4](https://arxiv.org/pdf/2010.09493#page=10) implies the first numerical hypothesis with 30 in place of 75. See [the full reduction](notes/falsifiable-abc.pdf) for the discriminant comparison and a second proof. This settles the conditional implication. The remaining unconditional question includes proving a suitable estimate on the special triples, or finding another route to exclude a minimal counterexample.

The [weighted CRT onset bound](notes/plotkin-onset.md) improves the first-term estimate to $A<q^{50/49}M$ in the unresolved normalized regime. It does not bound $q$ or compute the moving-form constant.

## Normalize once

Let $q_0$ be the original common difference. Reverse if necessary, remove the common square factor, restrict to the residue class imposed by the remaining squarefree gcd, and divide out the resulting square. This preserves all square hits. Minimality forbids genuine shortening, since the benchmark is nondecreasing. In arguments that start with an arbitrary counterexample instead, the normalization in the [determinant note](notes/rudin-determinant.pdf) allows a new step $q\le4|q_0|$ with no new prime factors.

Assume the [existing 157 bound](ARCHIVE.md#finite-input-and-related-work). For a least counterexample of length $N$ with $K$ hits we have

$$
K=Q_{24}(N)+1\ge22,\quad 0=n_1<\cdots<n_K=M=N-1,
\qquad x_i^2=a+qn_i,\quad a=x_1^2>0,\quad (a,q)=1.
$$

Deleting either endpoint has to destroy the excess, so both endpoints are hits. For the benchmark the $K$th hit has zero-based index

$$
t_K=\begin{cases}(3K^2-2K)/8& K\text{ even},\\(3K^2-4K+1)/8& K\text{ odd}.\end{cases}
$$

Thus $M<N\le t_K<X=3K^2/8$. Every proper arithmetic subprogression of length $6\le l<N$ contains at most $Q_{24}(l)$ hits.

The arguments at 2 in [the parity note, Section 4](notes/rudin-parity.pdf) and at 3 in [the rank note, Section 1](notes/rudin-local-rank.pdf) give $24\mid q$. The window argument excludes $q=24$. Use $Q=q/4$ for the local sign calculations. It is an even integer, distinct from the counting function $Q(N)$. The prime-factor theorem gives

$$
\omega(Q)=\omega(q)\ge K-4,\qquad Q\ge P_K=\prod_{i=1}^{K-4}p_i>X^{10}.
$$

In the determinant argument $W=\log q$, while the short parity proof uses $W=\log Q$. Do not interchange them in explicit constants.

## The gap between local signs and global roots

For each odd $p^e\parallel Q$ assign signs $x_i\equiv\sigma_{pi}x_1\pmod{p^e}$. At $2^e\parallel Q$ use modulus $2^{e+1}$. A prescribed sign at each prime gives a residue class by CRT. It says little by itself about the size of its least representative.

For a pair $i<j$ let $d_{ij}$ be the product of those full prime powers where the two signs differ. The exact identities

$$
u_{ij}=\frac{x_j+x_i}{2d_{ij}},\qquad
v_{ij}=\frac{x_j-x_i}{2Q/d_{ij}},\qquad
u_{ij}v_{ij}=n_j-n_i
$$

give positive integers. The coefficients on the left must recover the same $x_i$ across every incident pair. For example $d_{ij}u_{ij}-(Q/d_{ij})v_{ij}=x_i$ and $d_{ij}u_{ij}+(Q/d_{ij})v_{ij}=x_j$. The weighted sign bounds retain only part of these simultaneous equations. A possible next attack is to combine the small factor pairs with consistency around cycles. A construction of an abstract sign matrix does not produce actual roots.

For a nonempty even set $S$, write $Q_\pm(S)$ for the product of prime powers whose sign product on $S$ is $\pm1$. The [local sign proof](notes/rudin-parity.tex) expands the square root of $\prod_{i\in S}(T+4n_i)$ at infinity and uses its integral polynomial part. For $|S|=6$ it gives $Q_-\ge5918$ and $Q_+\ge204$. The estimates apply to the step of one progression, regardless of how large it is.

## Why the naive three-pair descent breaks

Take three distinct pairs of hits with lower indices $r_i$ and common positive gap $d$. For higher and lower roots $y_i,z_i$ write

$$
U_i=(y_i+z_i)/2,\qquad V_i=(y_i-z_i)/2,\qquad U_iV_i=Qd.
$$

Then $U_i^2+V_i^2=a+4Qr_i+2Qd$. The auxiliary ratios

$$
m=\frac{U_2U_3-V_2V_3}{V_1^2},\qquad
n=\frac{U_2V_3-V_2U_3}{U_1^2}
$$

satisfy $mn=4(r_2-r_3)/d$ by multiplication. Bounding the product does not bound the individual denominators.

For $1+24k$, take $(y_i,z_i)=(31,29),(17,13),(11,1)$. Then $r=(35,7,0)$, $d=5$, $Q=6$, $U=(30,15,6)$, $V=(1,2,5)$. The divisibility vectors of $U$ are $(1,0,1)$ at 2 and $(1,1,1)$ at 3. Here $m=80$ and $n=7/100$, so even $d^2 n$ is nonintegral. This is a counterexample to the denominator shortcut, within the benchmark itself.

Each prime dividing $Q$ divides exactly one of $U_i,V_i$ for each pair. Interchanging them in one pair flips the parity at **every** prime. It cannot remove a difference in parity between primes. Canceling repeated endpoints in the three pairs leaves a nonempty even set of at most six indices, because distinct fixed-gap edges form a forest. The parity theorem therefore forces both parities in any minimal counterexample. At $K\ge61$ some such triple exists and all eight patterns occur on every such triple. Any descent that uses just four patterns of one parity misses the required case.

### An identity retaining both parities

Put $w_i=U_i/V_i$. The equations give $w_i+w_i^{-1}=4r_i/d+2+a/(Qd)$. The $w_i>1$ are distinct. If the unique fractional linear interpolant through $(r_i,w_i)$ has the form $w(t)=s(t+g)/(t+f)$ with $s\ne0$ and $f\ne g$, then

$$
d^2(f-g)^4=16\prod_{i=1}^3(f+r_i)(g+r_i).
$$

Indeed $s^2(t+g)^2+(t+f)^2-s(t+g)(t+f)(4t/d+2+a/(Qd))$ is a cubic with leading coefficient $-4s/d$ and roots $r_i$. Evaluate at $-f$ and $-g$ and multiply. This identity alone supplies no bound on $q$. An application must also justify the parametrization or cover interpolants whose numerator or denominator is constant.

## Other routes and their limits

1. **Heights.** The blowup of $\mathbb P^7$ at 128 sign points gives $H(z)\le C L(z)^2$ off an exceptional hypersurface under Vojta. Interpolation works once there are more signed roots than its individual degree plus two. Qualitative Vojta controls neither that degree nor $C$. Section 4 of [the height note](notes/strong-rudin.pdf) states two sufficient numerical conditions solely to measure this gap.
2. **Growth.** The [determinant proof](notes/rudin-determinant.tex) uses shared Taylor columns to force enormous steps. Six hits give a point at $a/q$ on $y^2=\prod_{i=1}^6(T+n_i)$. Using the announced estimate exactly as stated there gives a finite range for $K$. Finiteness is insufficient. The [five-hit argument](notes/five-hits.md) avoids that announcement but has its own conditional and ineffective bound.
3. **Ranks.** For each even subset $S$ with at least four indices, take the Jacobian of $y^2=\prod_{n\in S}(T+n)$. At the first ternary digit where the indices differ, two odd class counts and one count at least four force rank at least two. A 2-Selmer dimension at most $|S|-1$ would then give a contradiction via rational 2-torsion. No proof selects such a subset in every admissible index set. The benchmark also has local rank lower bounds, so an upper-bound argument must use the strict excess.
4. **Root shapes.** The [positive lattice formula](structure/determinant/positive_lattice_reduction.md) computes the least index span $\Phi(D)$ for prescribed primitive positive offsets. A global bound $\Phi(D)\ge t_{|D|}$ for $|D|\ge22$ would suffice with the small cases. Keep both orientations and allow nonprimitive lattice vectors. For $D=\{0,14,65,170\}$ the optimum is $(c,h)=(3245,5)$ and $\Phi=15$. Reflection gives $\Phi=7$. Treating these as identical loses information.
5. **Finite catalogues.** The [weighted Behrend construction](structure/rigidity/audited_pattern_lemmas.md) shows that merely excluding any fixed finite list of affine patterns of at least three indices cannot force even a square-root bound. The constructed sets need not be realizable by squares.

For the next proof attempt, record the exact input theorem and whether its constants are uniform in the chosen indices. Test any new identities on the benchmark, including the example above. A complete proof has to exclude every surviving $K$ and every normalized step, or explicitly derive that conclusion from a named, established conjecture.

</details>
