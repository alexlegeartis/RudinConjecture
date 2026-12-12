# An infinite quadratic family of four roots at critical width

This construction shows that the five-point cutoff in the low-degree obstruction is sharp. It supplies four congruent-square roots inside an interval shorter than the square root of the modulus for infinitely many moduli. It does not contradict Rudin's conjecture: the corresponding progression length grows while the construction guarantees only four squares.

For an integer t≥0, put

\[
r=1378+3094t,
\quad u=2r+3,\quad v=r+5,\quad
w=5r-1,\quad z=3r-2.
\]

Define offsets

\[
A=7uv,\qquad B=13vw,\qquad C=17uw,
\]

and set

\[
G=1547uv wz,\qquad q=4G,
\]

\[
s=60r^3+129r^2-252r-79.
\]

The four positive roots are

\[
s,\quad s+2A,\quad s+2B,\quad s+2C.
\]

## Exact square congruences and progression positions

Direct polynomial identities give

\[
\frac{A(A+s)}G=\frac{4r+13}{221}=25+56t,
\]

\[
\frac{B(B+s)}G=\frac{2(5r+12)}{119}=116+260t,
\]

\[
\frac{C(C+s)}G=\frac{20r+13}{91}=303+680t.
\]

Therefore the four roots have equal squares modulo q, and their square values occur in the progression \(s^2+qn\) at indices

\[
\boxed{0,\quad25+56t,\quad116+260t,\quad303+680t.}
\]

The resulting progression has length \(304+680t\). Section 6 below proves that this is the shortest positive progression realizing this oriented primitive root shape.

## Critical width

All u,v,w,z are positive. The differences satisfy

\[
B-A=17vz,\qquad C-A=26uz,\qquad C-B=7wz,
\]

so \(0<A<B<C\). The root interval has width 2C. Moreover

\[
G-C^2=uw\left(1547vz-289uw\right),
\]

\[
1547vz-289uw
=1751r^2+16354r-14603>0\qquad(r\ge1).
\]

Thus \((2C)^2<4G=q\), as required. The limiting margin is

\[
\frac G{C^2}\longrightarrow
\frac{46410}{28900}=1.6058823529\ldots.
\]

## Primitive offsets and exact maximal invariant

The chosen congruence class has

\[
r\equiv6\pmod7,\qquad
r\equiv0\pmod{13},\qquad
r\equiv1\pmod{17},\qquad r\equiv0\pmod2.
\]

The identities

\[
u-2v=-7,\qquad2w-5u=-17,\qquad w-5v=-26
\]

and these residues show that u,v,w are pairwise coprime. The same residues exclude any common factor contributed by the coefficients 7,13,17. Hence gcd(A,B,C)=1.

The three anchored cubic products are

\[
AB(B-A)=Gv^2,\qquad
AC(C-A)=2Gu^2,\qquad
BC(C-B)=Gw^2.
\]

Since gcd(u,v)=1 and v is odd, \(\gcd(v^2,2u^2,w^2)=1\). Consequently

\[
\gcd\{AB(B-A),AC(C-A),BC(C-B)\}=G.
\]

So this is a primitive family with the exact inverse-offset invariant, not an artifact of an omitted common factor.

## Origin of the construction

The conic

\[
49YZ-338XZ+289XY=0
\]

contains the three coordinate points, the Boolean point (1,1,1), and the known critical offset point (14,65,170). A homogeneous parametrization is

\[
(X,Y,Z)
=\left(49UV,\;V(338U-289V),\;U(338U-289V)\right).
\]

Use \(U=34r+51\), \(V=13r+65\), then divide all three coordinates by 1547. This gives A,B,C above. Their leading coefficients are exactly 14,65,170, explaining why the limiting invariant ratio reproduces \(46410/170^2\).

At r=0 the unordered offset set is \(\{0,105,-65,-51\}\). Translating it by 65 recovers \(\{0,14,65,170\}\), with invariant G=46410. The progression-integrality class r=1378+3094t was selected to make the displayed cubic center work without adding a quartic multiple of the modulus polynomial.

## 6. This realization is the exact minimum for the oriented shape

For a primitive shape with diameter H, invariant G, and residue s modulo G, its positive lattice is

\[
\Lambda=\{(c,h)\in\mathbb Z_{>0}^2:c\equiv sh\pmod G\}.
\]

The shortest progression for the oriented shape has length

\[
1+\frac HG\min_{(c,h)\in\Lambda}(c+Hh).
\]

The scalar h must be allowed to vary; h=1 is not generally optimal. The proof and exact algorithm are in `lattice_optimization.md`.

**Small-center criterion.** If s>0 and \(s(s+H)<GH\), then automatically s<G, and the unique minimum is \((c,h)=(s,1)\). Indeed, any point with objective at most \(M_0=s+H\) and \(sh\ge G\) would satisfy \(Hh\ge GH/s>M_0\), a contradiction. For all remaining h, the least positive c is sh, so \(c+Hh\ge h(s+H)\), with equality at the minimum only when h=1 and c=s.

For the present family, H=C and

\[
\begin{aligned}
GH-s(s+H)
={}&2(r+5)(3r-2)\bigl(
1314350r^4+3417190r^3\\
&\qquad{}+1434977r^2-1023233r+118859
\bigr).
\end{aligned}
\]

This is positive for r≥1: combine the quadratic and negative linear term, using \(1434977r^2-1023233r\ge411744r>0\). Also s>0 for all r≥2. Thus the criterion applies to every r=1378+3094t, and proves the exact minimum

\[
\boxed{N_{\min}(D(t))=304+680t\quad(t\ge0).}
\]

This statement concerns D in its displayed orientation. Replacing D by C−D gives a different primitive root shape, whose lattice minimum can differ.

## First example and limitation

For t=0, the offsets are

\[
(A,B,C)=(26709879,123857331,323114767),
\]

\[
q=672110504683236528,\qquad s=157244337821,
\]

with square indices 0,25,116,303. The attached `verify_four_root_family.py` checks all eleven polynomial identities exactly and verifies six numerical instances using integers.

The center has degree three, the root offsets have degree two, and the modulus has degree four. Consequently the square-value progression span has degree one. This explicitly exhibits why controlling root width alone does not produce a dense family of squares in short arithmetic progressions.
