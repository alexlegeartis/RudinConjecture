# Eventual classification of strong Rudin maximizers

**Result (13 December 2026).** Assuming Theorem B of [OpenAI, *The abc conjecture*](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-abc-conjecture-December-11-2026/build/main.tex) as stated, the following holds for all sufficiently large $N$. Put $K=Q_{24}(N)$ and let $t_j$ be the index of the $j$th square in $24n+1$ (starting with $t_1=0$).

Every progression of length $N$ maximizing the number of squares has exactly $K$ squares. After reversal if necessary and division by a positive common square, its terms are precisely one of the following progressions:
- $24n+1-24m$, with integer $0\le m\le N-1-t_K$;
- $24n+25$, only if $N=t_{K+1}$.

In particular, at each sufficiently large record length $N=t_K+1$ there is exactly one class, represented by $24n+1$. This gives the eventual form of the [super-strong conjecture of González-Jiménez and Xarles (2014)](https://doi.org/10.1112/S1461157013000259). The proof below uses no finite verification or determinant bound. It does not give a numerical cutoff, solve the conjecture at every length, or constitute a Lean proof.

## 1. Five positive square hits bound the step

First suppose $\gcd(a,q)=1$ and $q>0$. If there are five positive hits, take their indices in increasing order and put the first at index zero. Let $A$ be the first square and $0=d_0<\cdots<d_4<N$ the offsets. The shift preserves $\gcd(A,q)=1$. Set
\[
H=\log\max(A,q),\qquad F(X,Y)=\prod_{i=0}^4(X+d_iY).
\]
The form is squarefree and primitive. Its coefficient sum is $\prod_i(1+d_i)\le N^4$, so $h(F)\le 4\log N$. The first factor of $F(A,q)$ is at most $e^H$ and each other factor is at most $Ne^H$. Since every factor is a positive square, the truncated count on $\mathbb Q$ at $(A:q)$ is at most $(5/2)H+2\log N$. Theorem B with $(d,r,\eta)=(1,5,1/4)$ gives
\[
(11/4)H\le (5/2)H+2\log N+C(1+4\log N),\qquad
H\le 4C+(16C+8)\log N.
\]
In particular $q$ is bounded by a fixed power of $N$ times a constant. Progressions with fewer than five positive hits have at most five square hits including zero.

## 2. A uniform gap separates the primitive step 24

Let $R_q(a)$ be the number of square roots of $a$ modulo $q$ (use $R_1=1$). The roots of hits in the progression lie in an interval of length at most $\sqrt{q(N-1)}$; this holds also if the initial terms are negative, by comparing the first and last nonnegative square. Therefore the number of hits is at most
\[
\frac{R_q(a)}{\sqrt q}\sqrt N+R_q(a).
\]
The Chinese remainder theorem gives $R_q(a)\le 2^{\omega(q)+1}$. For any fixed $\varepsilon>0$, the factors 2 for primes $p\ge 2^{1/\varepsilon}$ can be bounded by $p^\varepsilon$, while the finitely many smaller primes contribute a constant. The polynomial bound on $q$ consequently makes the additive term $o(\sqrt N)$ uniformly over the progressions under consideration.

For odd primes the local factor in $R_q(a)/\sqrt q$ is at most $2/p^{e/2}$ at $p^e$, $e\ge1$. At $2^e$ the factors for $e=0,1,2,3$ are at most $1,1/\sqrt2,1,\sqrt2$, and the bound decreases past $e=3$. The only odd prime power that can improve the factor by inclusion is $3^1$. Thus the unique step attaining the largest possible density coefficient is $24$, with $\sqrt{8/3}$, attained by $24n+1$. Without any prime $\ge5$, a step other than $24$ has coefficient at most $\sqrt2$. With such a prime its coefficient is at most $\sqrt{8/3}\,(2/\sqrt5)=\sqrt{32/15}$, attained by $120n+1$. The runner-up statement is about the leading coefficient for a **different primitive step**, not about translations of the same step.

For general $(a,q)$ reverse if necessary and write $\gcd(a,q)=u^2v$ with $v$ squarefree. After dividing by $u^2$, write the progression as $v(A+Bn)$ with $(A,B)=1$. A hit requires $v\mid A+Bn$, and if this class is nonempty then $(B,v)=1$. Passing to that one class modulo $v$ and dividing the terms by $v^2$ leaves exactly the same square hits in a primitive progression of length at most $\lceil N/v\rceil$. For $v\ge2$ its upper coefficient per $\sqrt N$ is thus at most $\sqrt{4/3}$, strictly below the benchmark. The error remains uniform: primitive progressions of bounded length have bounded counts, and the estimates for growing primitive length have a uniform $o(\sqrt N)$ error since the primitive length is at most $N$. No parity compression is needed. It follows that for large $N$ every maximizer has $v=1$ and primitive step $24$.

## 3. Exact classification of the translates

A primitive progression of step $24$ containing a square has $a\equiv1\pmod{24}$, since a unit square modulo 24 is 1. Thus it cuts out an interval in the sequence with square indices
\[
 t_{2s}=(3(2s)^2-2(2s))/8,\qquad
 t_{2s+1}=(3(2s+1)^2-4(2s+1)+1)/8
\]
for the valid positive subscripts. There are no negative indices of squares. Its consecutive gaps starting from hit one are $1,1,3,2,5,3,\ldots$, increasing separately along the two parities. The spans of $K$ consecutive hits increase along either parity of the starting hit. The first two spans are $t_K$ and $t_{K+1}-1$, so for $K\ge3$ the shortest span is $t_K$. This also proves that an interval of length $N$ cannot contain $K+1$ hits when $K=Q_{24}(N)$.

The span for start three is $t_{K+2}-2>t_{K+1}-1$ for $K\ge3$. The span for start four is $t_{K+3}-5$, at least the span for start three, because $t_{K+3}-t_{K+2}\ge3$. Thus starts at or after three cannot fit in an interval of length $N\le t_{K+1}$. For start one, the interval can start at any integer between $t_K-(N-1)$ and zero, giving the negative translates in the statement. For start two, the interval fits only when $N=t_{K+1}$ and it starts exactly at $t_2=1$, giving $24n+25$. All listed intervals attain $K$.
