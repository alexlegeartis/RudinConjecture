# Two audited statements about a pattern-based attack on Rudin's conjecture

These statements do not prove or disprove Rudin's conjecture. The first is an explicit application of the standard weighted Behrend construction. The second is an elementary finite-candidate consequence of the genus-5 pattern curve and Faltings' theorem. No claim of novelty is made.

## 1. A finite library of affine index patterns cannot force a square-root bound

For a finite set of integers I containing at least two elements, put

\[
g(I)=\gcd\{i-\min I:i\in I\},\qquad
\sigma(I)=\frac{\max I-\min I}{g(I)}.
\]

Thus sigma(I) is the span after translating the first index to zero and dividing the resulting indices by their gcd. A nonconstant affine copy of I is a set u+vI with v nonzero; rational u and v are allowed when all image indices are integers.

**Theorem 1.** Fix an integer M at least 2. There is a constant C_M such that for every sufficiently large N there exists

\[
S\subseteq\{0,1,\ldots,N-1\},\qquad
|S|\ge N\exp(-C_M\sqrt{\log N}),
\]

containing no nonconstant affine copy of any integer pattern I with at least three elements and sigma(I) at most M.

In particular, if F is any fixed finite library of unrealizable square-index patterns, avoidance of all affine copies of the members of F does not, by itself, imply an O(sqrt(N)) cardinality bound.

**Proof.** Let d at least 2 and k at least 1 be integers, and set

\[
B=M(d-1)+1.
\]

The d^k vectors in {0,...,d-1}^k have squared norms in the integer interval [0,k(d-1)^2]. Consequently some sphere contains a set V of at least

\[
\frac{d^k}{k(d-1)^2+1}
\]

of these vectors. Encode a vector v by

\[
\phi(v)=\sum_{j=0}^{k-1}v_j B^j,
\]

and put S=phi(V). These are distinct integers in [0,B^k-1].

Suppose positive integers alpha and beta satisfy alpha+beta at most M and

\[
\alpha x+\beta z=(\alpha+\beta)y,
\qquad x,y,z\in S.
\]

Each coefficient of B^j on either side is at most M(d-1)=B-1, so there are no carries. The equality therefore holds coordinate by coordinate between the digit vectors X,Y,Z:

\[
Y=tX+(1-t)Z,\qquad t=\frac{\alpha}{\alpha+\beta}\in(0,1).
\]

Since X,Y,Z have the same squared norm R,

\[
R=\|Y\|^2
=t\|X\|^2+(1-t)\|Z\|^2-t(1-t)\|X-Z\|^2
=R-t(1-t)\|X-Z\|^2.
\]

Hence X=Y=Z and x=y=z.

Now normalize a pattern I as in the definition of sigma. Three distinct normalized indices r<s<t satisfy

\[
(t-s)r+(s-r)t=(t-r)s,
\]

where the two positive coefficients on the left sum to t-r at most M. The same identity holds for any affine images of the three indices, including under a negative or rational dilation. Thus no nonconstant affine copy of I lies in S.

To obtain the stated size, take

\[
k=\lfloor\sqrt{\log N}\rfloor,
\qquad d=\left\lfloor\frac{N^{1/k}}{M}\right\rfloor.
\]

For sufficiently large N, d at least 2, B at most Md at most N^{1/k}, and d at least N^{1/k}/(2M). Therefore S fits in [0,N-1], and

\[
|S|\ge\frac{d^{k-2}}k
\ge\frac{N^{1-2/k}}{k(2M)^{k-2}}
\ge N\exp(-C_M\sqrt{\log N}).
\]

For the final assertion, choose M at least the maximum normalized span of every pattern in F. The constructed sets avoid every prescribed obstruction but satisfy |S|/sqrt(N) tending to infinity. This is a counterexample to the proposed combinatorial implication from those constraints. It is not asserted that S itself occurs as the square-index set of a rational progression. QED.

### An explicit version when the pattern horizon grows

The exact construction also yields the following uniform numerical statement. If M at least 2 and N^{1/7}/M at least 2, then

\[
|S|\ge\frac{N^{5/7}}{224M^5}
\]

while S avoids every pattern of normalized span at most M. Indeed, use k=7 and d=floor(N^{1/7}/M), and note that

\[
\frac{d^7}{7(d-1)^2+1}\ge\frac{d^5}7,
\qquad d\ge\frac{N^{1/7}}{2M}.
\]

Consequently, for any fixed epsilon with 0<epsilon<3/70, a pattern horizon

\[
M\le N^{3/70-\varepsilon}
\]

still permits avoiding sets of size at least N^{1/2+5 epsilon}/224. The exponent 3/70 is just an explicit consequence of this construction; it is not claimed optimal.

### Attribution and sources

The weighted digit-sphere construction is standard. Deng, Tidor and Zhao explicitly define the relations alpha*x+beta*z=(alpha+beta)*y with positive alpha,beta and bounded sum in Definition 3.1. The statement immediately following their Lemma 3.2 gives the same N exp(-C sqrt(log N)) lower bound and cites Ruzsa, Theorem 2.3. The proof above is included so that the application to arbitrary affine index patterns and the variable-horizon estimate are independently checkable.

- F. A. Behrend, *On Sets of Integers Which Contain No Three Terms in Arithmetical Progression*, Proceedings of the National Academy of Sciences of the United States of America **32**(12) (1946), 331-332. DOI: [10.1073/pnas.32.12.331](https://doi.org/10.1073/pnas.32.12.331). [Original paper](https://pmc.ncbi.nlm.nih.gov/articles/instance/1078964/pdf/pnas01693-0039.pdf).
- I. Z. Ruzsa, *Solving a linear equation in a set of integers I*, Acta Arithmetica **65**(3) (1993), 259-282. DOI: [10.4064/aa-65-3-259-282](https://doi.org/10.4064/aa-65-3-259-282). [Publisher record](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/65/3/107841/solving-a-linear-equation-in-a-set-of-integers-i).
- Mingyang Deng, Jonathan Tidor and Yufei Zhao, *Uniform sets with few progressions via colourings*, Mathematical Proceedings of the Cambridge Philosophical Society **179**(1) (2025), 79-103. DOI: [10.1017/S0305004125000106](https://doi.org/10.1017/S0305004125000106). [Full publisher text, Section 3](https://www.cambridge.org/core/journals/mathematical-proceedings-of-the-cambridge-philosophical-society/article/uniform-sets-with-few-progressions-via-colourings/5D24E3F75D7C91796E91C7D7C9A46C29).

## 2. Finite candidates give a Helly-type bound on an obstruction's cardinality

Fix an admissible class P of rational progressions a+qn with q nonzero, closed under multiplication by nonzero rational squares. It may be all such progressions, or the restricted class a>0,q>0 relevant to positive increasing progressions. Identify two progressions only when

\[
(a',q')=(c^2a,c^2q)\quad\text{for some }c\in\mathbb Q^\times.
\]

This equivalence preserves every square-index condition. It preserves the sign of q and makes no identification by translating or reflecting the index set. Each class that has square values at a nonempty index set has a unique integral representative with gcd(a,q) squarefree: clear denominators by a rational-square scaling and then remove the largest common square factor. Uniqueness follows by comparing the minimum p-adic valuations of a and q, which are 0 or 1 in both representatives.

For a finite index set I, let P_I be the set of admissible equivalence classes square-valued at every index in I, allowing zero as a square unless the admissible class already forces strict positivity.

**Theorem 2.** If I consists of five distinct integers, then b_I=|P_I| is finite. If S is any finite index set containing I and P_S is empty, then there is J with

\[
I\subseteq J\subseteq S,
\qquad |J|\le5+b_I,
\qquad P_J=\varnothing.
\]

**Proof of finiteness.** Write I={i_0,...,i_4} in increasing order. The projective curve X_I in P^4 is defined by

\[
(i_1-i_0)X_j^2-(i_j-i_0)X_1^2+(i_j-i_1)X_0^2=0,
\qquad j=2,3,4.
\]

This is the square-pattern curve. For any five distinct indices it is a smooth projective geometrically irreducible curve of genus 5. This is the k=4 case of Gonzalez-Jimenez and Xarles, Proposition 2(1), in the published 2014 paper. Equivalently, it is a smooth complete intersection of three quadrics in P^4; adjunction gives a canonical divisor of degree 8, hence genus 5.

Here smoothness does not require any genericity assumption on the five indices. After choosing homogeneous coordinates, the equations imply X_j^2=a+q i_j for some a,q over the coordinate field. At a geometric point at most one coordinate can be zero: two zero coordinates would force a=q=0 and then every coordinate would be zero. The displayed equations' Jacobian consequently has rank 3 everywhere. Geometric irreducibility may also be seen from the function field obtained by adjoining the four square roots of (t+i_j)/(t+i_0), j=1,...,4: the four squareclasses are independent, as is seen by their valuations at t=-i_j.

A rational progression square-valued on I supplies a rational projective point [x_0:...:x_4] with x_j^2=a+qi_j. Conversely a rational point gives

\[
q=\frac{x_1^2-x_0^2}{i_1-i_0},
\qquad
a=\frac{i_1x_0^2-i_0x_1^2}{i_1-i_0}.
\]

Changing homogeneous representatives multiplies (a,q) by a rational square, exactly the chosen equivalence. The points with q=0 are precisely the 16 constant points [1:±1:±1:±1:±1], which are excluded. Restricting to positive q or positive a only removes points. Faltings' theorem makes X_I(Q) finite, proving b_I finite.

**Proof of the obstruction bound.** If P_I is empty, take J=I. Otherwise, for each P in P_I choose j_P in S at which P fails to take a rational square value. Such an index exists because no candidate realizes all of S. Set

\[
J=I\cup\{j_P:P\in P_I\}.
\]

This set has at most 5+b_I elements. Any admissible progression realizing J would belong to P_I and would fail at its own chosen index, a contradiction. QED.

### The conditional uniform version

Suppose that, for this family of genus-5 curves, there is an absolute bound B_5 for |X_I(Q)| as I varies. The usual uniformity conjecture for rational points on genus-5 curves would imply such a bound. Then b_I at most B_5-16, so every unrealizable set with at least five elements has an unrealizable subset of size at most 5+B_5-16. A coarser bound 5+B_5 is often simpler to state.

For the positive increasing class a>0,q>0 and I contained in the nonnegative integers, every selected value is positive. Each progression class therefore corresponds to exactly 16 projective choices of signs, giving the sharper estimate

\[
b_I\le\left\lfloor\frac{B_5-16}{16}\right\rfloor.
\]

This denominator must not be used indiscriminately if zero selected values are allowed: then a nonconstant sign orbit can have only eight projective points. The unrefined bounds remain valid in every case.

The unconditional theorem fixes I before invoking Faltings. It supplies no coefficient-independent numerical bound for b_I, no algorithm for enumerating P_I, and no bound on the span of the resulting obstruction J. The conditional uniform version bounds cardinality, not normalized span. Thus it is fully compatible with Theorem 1.

### Sources

- Enrique Gonzalez-Jimenez and Xavier Xarles, *On a conjecture of Rudin on squares in arithmetic progressions*, LMS Journal of Computation and Mathematics **17**(1) (2014), 58-76. DOI: [10.1112/S1461157013000259](https://doi.org/10.1112/S1461157013000259). Use **Proposition 2** in the published version, not the numbering of the earlier preprint. Parts (1) and (4) give the genus and the progression correspondence. [Published PDF](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/CCC59F8F8B8FB126A3ED6C8ADF6E8393/S1461157013000259a.pdf/on_a_conjecture_of_rudin_on_squares_in_arithmetic_progressions.pdf).
- Gerd Faltings, *Endlichkeitssatze fur abelsche Varietaten uber Zahlkorpern*, Inventiones Mathematicae **73**(3) (1983), 349-366. DOI: [10.1007/BF01388432](https://doi.org/10.1007/BF01388432). [Publisher record](https://link.springer.com/article/10.1007/BF01388432). Original title with accents: *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*. The finiteness theorem used here is that a smooth projective curve of genus at least 2 over a number field has finitely many rational points over that field.

## What these statements suggest for a continuing attack

A finite computation can certify many index patterns as impossible and can extend an initial range of Q(N). Theorem 1 explains exactly why increasing the number of translates or dilates of a fixed list cannot turn that success into an asymptotic proof. New shapes of increasing normalized span, or additional arithmetic constraints on a common (a,q), are indispensable.

Theorem 2 suggests a focused role for higher-genus uniformity: it would make the size of a necessary obstruction uniformly bounded, while allowing its ratio complexity to increase with N. A successful global use would still have to prove a square-root extremal theorem for that unbounded-span family, or control the compatibility of candidate progressions on overlapping five-index sets. Neither step follows from Faltings or from the finite-candidate lemma.
