# Physical cut for the symmetric normalized quartet (3,5,8)

This note establishes a physical exclusion, not closure of the entire fourth-offset-296 branch. See `Symmetric358.lean` for the checked portion; the rational-point classification is not formalized there.

## Exact theorem and physical index ingress

There are no rational q≠0 and A with A,A+3q,A+5q,A+8q all rational squares. If one endpoint equals zero, reflect if necessary to get zero at the start, then (3q,5q) cannot both be squares: the quotient 5/3 has odd valuations at 3,5. A zero interior would force a negative endpoint. Otherwise all values are strictly positive. Write them as r0²,r3²,r5²,r8². Set
[
 x=15r8^2/r0^2,qquad y=120r3r5r8/r0^3.
]
Then (x+9=24r5^2/r0^2) and (x+25=40r3^2/r0^2), so (E:y^2=x(x+9)(x+25)). Since the progression is nonconstant, (x>0) and (x\ne 15). We show that 15 is the only positive rational abscissa on E.

For the physical witness, take A equal to the progression value at offset 342 and q equal to the actual step. The normalized gap list is literally (3,5,8), with dilation 1 here. Arbitrary positive dilations replace q by d·q, and reflection interchanges 3 and 5, leaving the same shape. This arithmetic conclusion is independent of any step height, archive coverage, admissible residual windows, or whether the recorded row currently passes. A new exact direct-forbidden branch for this one normalized key would kill the already exhibited 296 Short countercontrol, not automatically all countercontrols or a complete branch.

## Complete 2-descent check

For any rational affine E point off the three roots, write (x=T/B^2, y=C/B^3) with coprime integers T,B and B>0. (A negative valuation of x at a denominator prime gives (v(y^2)=3v(x)), so it is even.) The three integer factors (T,T+9B^2,T+25B^2) have square product. Any prime shared by two is prime to B and divides their pair difference: p=3 can be shared only by the first two, p=5 only by first and third, p=2 only by the last two. No prime divides all three. Thus the signed squarefree classes are exactly of the form
[
(d_0,d_1,d_2)=(\sigma3^b5^c,\ \sigma2^a3^b,\ 2^a5^c),\qquad a,b,c\in\{0,1\},\ \sigma=\pm1,
]
in the sense that only those possibilities can occur. The third factor is positive and the first two share a sign, as their ordered product is a positive square. Write (T=d_0 U^2, T+9B^2=d_1 V^2, T+25B^2=d_2 W^2).

* At 3, divide the first difference by (3^b) and reduce mod 3. If a≠c, the coefficients 2^a and 5^c differ by a non-square, so equality of their square products forces U≡V≡0: squares are exactly 0,1 mod 3. Then 3 divides T, so B is a unit. The third factor equation now gives (2^a5^c W^2\equiv 25B^2=1\pmod 3), impossible with its nonsquare factor. This includes U=0, V=0, W=0 residues; if W≡0 the last equality already fails.
* At 5, divide the second difference by (5^c) and reduce mod 5. If a≠b, the coefficients 2^a and (\sigma3^b) have opposite square character, since −1 is a square and 2,3 are nonsquares mod 5. Equality forces U≡W≡0. Again B is a unit and the first-shifted factor gives (\sigma2^a3^b V^2\equiv9B^2), a nonzero square on the right and either zero or nonsquare on the left. This handles the zero residues explicitly.

We obtain a=b=c. The complete-2-descent injection (E(\mathbb Q)/2E(\mathbb Q)\hookrightarrow(\mathbb Q^*/\mathbb Q^{*2})^2) uses the first two coordinates above on points away from the three roots (Silverman, *The Arithmetic of Elliptic Curves*, 2nd ed., X.1.4). Only (1,1), (−1,−1), (15,6), (−15,−6) can occur. The exceptional points O,(0,0),(−9,0),(−25,0) contribute only the first two pairs by the usual root-coordinate product convention. Full rational E[2] and Mordell–Weil give (|E(\mathbb Q)/2E(\mathbb Q)|=2^{\mathrm{rank}+2}), hence rank 0.

Discriminant Δ=16·9²·25²·16² makes both 7,11 good. Exact affine fiber sizes (in increasing x residues) are [1,2,0,1,0,1,2] at 7 and [1,0,1,0,2,0,0,2,1,0,0] at 11. Both groups have 8 points including O. Prime-to-p torsion injects at good p, so no odd torsion (use one of the two primes distinct from its order prime), and the 2-part has order at most 8. Here are all eight rational points: O, the three roots above, (15,±120), (−15,±30). For the latter pairs, the signed tangent slopes have absolute values 8 and 2, and doubling yields (0,0). Thus only positive x is 15, as required.

## Status and repository significance

This is not a new classification of rational points. The translation x=X−11 gives exactly (Y^2=X^3+X^2-160X+308), Cremona **240d4** in the [primary table, D4 row](https://johncremona.github.io/book/fulltext/table1.pdf#page=30), rank 0 and torsion order 8. [González-Jiménez and Xarles (2014)](https://arxiv.org/pdf/1301.5122#page=7), §§4,6, give the symmetric quartic conversion and compute ranks for the domain covering this tuple. The derivation above gives a short independent local proof and identifies its exact production use; no named prior 0358 cut was found in the checked repository files or current Sparse96 roster. Frozen small exporter marker for (3,5,8) is 0 (allowed, not an arithmetic exclusion).

In `quartet.hpp` (blob `c6e4c29e52231b8d2c5c613cb9e19eef3020e49a`) the parameters are u=9,v=25,bc=15; the first three class pairs fed into `cls` are (225,9),(−9,−144),(−25,−16). The first is trivial and the last two have equal squareclasses over every supported place, so with the one remaining base point class, `cls.rank≤2` and the production routine leaves the shape live at the dependency guard. Even bypassing that guard would not justify a generic rank-one search: the first homogeneous doubling sends base x=15 to x=0, so `maxIndex` obtains the sentinel rather than a valid height bound. Use a separate proved direct-forbidden key instead of changing the meaning of either guard.
