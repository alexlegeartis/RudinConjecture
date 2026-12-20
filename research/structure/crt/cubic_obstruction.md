# Extension to polynomial families of degree three

This note uses the definitions, the integer specialization lemma, and the local two-value condition in `polynomial_obstruction.md`. It includes one small exhaustive Boolean-vector certificate, verified with exact integer determinants by `verify_boolean_arc.py` and recorded in `boolean_arc_exact.json`.

## Statement

For a primitive polynomial family of degree at most three with at least five distinct offsets, either the family contains an additive parallelogram or its cubic-product polynomial gcd F has degree at most five. Therefore every nondegenerate such family eventually has \(G_t/H_t^2<1\), with a decay bound \(O(1/|t|)\) when h=3 and there is no parallelogram.

Here primitive means gcd 1 over Q[T], not gcd 1 at every integer specialization. The latter is handled separately by the fixed Bezout constant as in the earlier note.

## Reduction to five offsets

It is enough to treat \(0,D_1,D_2,D_3,D_4\) with polynomial gcd 1. Indeed, start with one offset of degree three. Its common gcd with all offsets is 1, so at most three further offsets are needed to remove all of its irreducible factors; each additional offset decreases the degree of the remaining gcd by at least one. Pad to four distinct nonzero offsets if fewer suffice. The gcd F of the full family divides the gcd of this five-point subfamily. A parallelogram in the subfamily is also one in the original family.

## Rank four

Suppose the four D_i span Q[T] of degree at most three. They form a basis. If a root α of F had multiplicity at least two, the local two-value condition would imply

\[
(D_1'(\alpha),\ldots,D_4'(\alpha))
  =c(D_1(\alpha),\ldots,D_4(\alpha))
\]

for some c: all zero-class polynomials have zero derivative, and all nonzero-class polynomials have the same value and the same derivative. But a linear combination of the D_i equals T−α; its value is 0 and derivative is 1 at α, contradicting this proportionality. Thus F is squarefree.

At each root α, the projective value vector of the D_i is one of the 15 nonzero Boolean vectors in Q⁴. Evaluation at four distinct parameter values has rank four, since the D_i are a basis and the ordinary Vandermonde determinant is nonzero. Consequently any four of the Boolean vectors arising at distinct F-roots are linearly independent. In particular their projective labels are distinct.

The exact finite lemma below says that there cannot be six such labels. Therefore deg F≤5.

**Finite Boolean lemma.** Among any six distinct nonzero vectors in \(\{0,1\}^4\), some four are linearly dependent over Q.

The attached verifier checks all 1,365 four-subsets using the integer 24-term determinant formula, then all 5,005 six-subsets. Its JSON output records one dependent four-subset for every six-subset. No six-subset survives. Five can occur, for example the four coordinate vectors and (1,1,1,1).

## Relations with support two or three

Suppose a nonzero linear relation among the D_i has support at most three. Support one is impossible because each D_i is a nonzero polynomial.

For support two, the polynomials are distinct scalar multiples. At every F-root their values must therefore both be zero: if nonzero they would be equal, forcing the scalar to be 1. The local multiplicity statement then gives F dividing either polynomial, so deg F≤3.

For support three, write \(aD_i+bD_j+cD_k=0\), with a,b,c nonzero. At an F-root their three binary labels belong to the zero-sum subsets of {a,b,c}. Besides the empty subset, these can be pairs whose coefficients sum to zero, or the full triple if a+b+c=0. A full triple and a pair cannot both occur because the remaining coefficient is nonzero.

If two pairs sum to zero, the polynomial relation is a scalar multiple of \(D_i=D_j+D_k\), after relabeling. This is a parallelogram together with 0, so it is already forbidden at critical width.

Otherwise there is at most one nonempty zero-sum subset. If it is a pair, the remaining polynomial is zero at every F-root to the full required multiplicity, and F divides it. If it is the full triple, F divides a nonzero difference of two of the D_i. If there is no nonempty subset, F divides any of these three nonzero polynomials. In all cases without a parallelogram, deg F≤3.

This covers rank one and rank two families, and rank three families whose relation has a zero coefficient.

## Rank three with four nonzero relation coefficients

Let \(\lambda_1D_1+\cdots+\lambda_4D_4=0\), with all \(\lambda_i\in\mathbb Q\setminus\{0\}\). Its nonzero Boolean solutions are the possible projective labels of F-roots.

If there are at least four such labels, including the zero vector gives at least five vertices of the four-cube in this hyperplane. Complement the coordinates with negative λ_i. As in Theorem 3 of the earlier note, the vertices become a positive-weight antichain of size at least five, so they are five or six of the two-element subsets. Equal weighted sums on at least five edges of K₄ force all four positive weights equal: the five-edge graph contains a triangle and is connected. Because the original zero vector transforms to a two-element subset, exactly two λ_i are positive and two negative. Thus λ is proportional to a permutation of (1,1,−1,−1). The polynomial relation is an additive parallelogram.

In the absence of a parallelogram there are at most three projective labels. The image lies in the projective plane defined by λ. If the labels are collinear, some nonzero linear form on that plane vanishes at every label. Its pullback is a nonzero polynomial of degree at most three divisible by F, including all multiplicities. Hence deg F≤3.

If there are three noncollinear labels, choose projective coordinates on the plane that send them to the three coordinate vertices. The three coordinate polynomials P₁,P₂,P₃ are nonzero and have degree at most three. Partition the factors of F into F₁,F₂,F₃ by their projective label, including each root's multiplicity. The local two-value condition gives

\[
F_2F_3\mid P_1,\qquad F_1F_3\mid P_2,\qquad F_1F_2\mid P_3.
\]

Summing degrees yields \(2\deg F\le9\), so deg F≤4. This finishes all rank-three cases and the proof.

## Limits

The coefficient-dependent specialization constant can be arbitrarily large. This theorem provides no uniform bound for arbitrary integer configurations, whose polynomial parametrizations might require higher degree or nonrational parameter curves. It does not prove Rudin's conjecture or the absolute short-root conjecture.
