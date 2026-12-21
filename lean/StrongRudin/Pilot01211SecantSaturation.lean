import StrongRudin.Pilot01211SaturationIngress

/-! Two Kummer-ratio witnesses obtained directly from a tangent double
and the secant of a pilot point with -T. This alternative requires no
global Kummer homomorphism for the odd-indivisibility step. -/
namespace StrongRudin.Quartet.Pilot01211.SecantSaturation

open SaturationIngress

def Cubic (u v X Z Y W : Int) : Prop :=
  Y^2*Z^3=W^2*X*(X+u*Z)*(X+v*Z)

def DoublesTo (u v X Z S B : Int) : Prop :=
  (X^2-u*v*Z^2)^2*B=4*X*Z*(X+u*Z)*(X+v*Z)*S

private theorem square_pos {x : Int} (h : x ≠ 0) : 0 < x^2 := by
  have ne : x^2≠0 := by
    rw [show x^2=x*x by grind]
    exact Int.mul_ne_zero h h
  have hp := Int.sq_nonneg x
  omega

/-- A denominator-cleared tangent abscissa is a rational square.
The denominator witness is 2Y Z², nonzero at a finite tangent. -/
theorem tangent_square {u v X Z Y W S B : Int}
    (hz : Z ≠ 0) (hy : Y ≠ 0)
    (curve : Cubic u v X Z Y W) (dbl : DoublesTo u v X Z S B) :
    ∃ U V : Int, V ≠ 0 ∧ S*V^2=B*U^2 := by
  have hZZ : Z^2 ≠ 0 := by have h := square_pos hz; omega
  refine ⟨W*(X^2-u*v*Z^2),2*Y*Z^2,Int.mul_ne_zero (Int.mul_ne_zero (by decide) hy) hZZ,?_⟩
  unfold Cubic at curve
  unfold DoublesTo at dbl
  calc
    S*(2*Y*Z^2)^2 = (4*Z*S)*(Y^2*Z^3) := by grind
    _ = W^2*(4*X*Z*(X+u*Z)*(X+v*Z)*S) := by rw [curve]; grind
    _ = B*(W*(X^2-u*v*Z^2))^2 := by rw [← dbl]; grind

/-- Shifting the root -20 to zero gives the two nonzero factors
X'-20Z, X'-11Z and adds 20 to the doubled abscissa. Both the
curve equation and the duplication formula transport exactly. -/
theorem tangent_shift20 {X Z Y W S B : Int}
    (curve : Cubic 9 20 X Z Y W) (dbl : DoublesTo 9 20 X Z S B) :
    Cubic (-20) (-11) (X+20*Z) Z Y W ∧
      DoublesTo (-20) (-11) (X+20*Z) Z (S+20*B) B := by
  constructor
  · unfold Cubic at curve ⊢
    grind
  · have hF : ((X+20*Z)^2-(-20)*(-11)*Z^2)^2 =
        (X^2-9*20*Z^2)^2+20*(4*X*Z*(X+9*Z)*(X+20*Z)) := by grind
    have hG : 4*(X+20*Z)*Z*((X+20*Z)+(-20)*Z)*((X+20*Z)+(-11)*Z) =
        4*X*Z*(X+9*Z)*(X+20*Z) := by grind
    unfold DoublesTo at dbl ⊢
    rw [hF,hG]
    grind

private theorem positive_square_ratio_of_eq {A : Nat} {N U V : Int}
    (hA : 0 < A) (hN : N≠0) (hV : V≠0)
    (he : N*V^2=(A:Int)*U^2) : PositiveSquareRatio N A := by
  have hV2 : V^2≠0 := by have h := square_pos hV; omega
  have hU : U≠0 := by
    intro hz
    have eq : N*V^2=0 := by simp [he,hz]
    exact Int.mul_ne_zero hN hV2 eq
  have hA' : (0:Int)<(A:Int) := by omega
  have H1 : 0 < N*V^2 := he ▸ Int.mul_pos hA' (square_pos hU)
  have Hp := Int.pos_of_mul_pos_left H1 (square_pos hV)
  have hV' : 0 < V.natAbs := by
    have h : V.natAbs ≠ 0 := fun h0 => hV (Int.natAbs_eq_zero.mp h0)
    omega
  exact ⟨Hp,U.natAbs,V.natAbs,hV',by rw [Int.natAbs_pow_two,Int.natAbs_pow_two,he]⟩

/-- At a root e, evaluate the secant y-value M/L. The two first
abscissae shifted by e are cN/A and c, and the chord's third one
is S/B=(U/V)². This transfers the two exact polynomial
identities to the single rational-square witness N/A. -/
theorem ratio_from_chord {A B : Nat} {N S c U V M L : Int}
    (hA : 0 < A) (hB : 0 < B) (hN : N≠0) (hS : S≠0)
    (hc : c≠0) (hV : V≠0) (hL : L≠0)
    (tangent : S*V^2=(B:Int)*U^2)
    (chord : (A:Int)*(B:Int)*M^2=c^2*N*S*L^2) :
    PositiveSquareRatio N A := by
  have hu : U≠0 := by
    intro h
    have hz : S*V^2=0 := by simp [tangent,h]
    have hv : V^2≠0 := by have j := square_pos hV; omega
    exact Int.mul_ne_zero hS hv hz
  have den : c*U*L≠0 := Int.mul_ne_zero (Int.mul_ne_zero hc hu) hL
  have hB0 : (B:Int)≠0 := by omega
  have er : N*(c*U*L)^2 = (A:Int)*(M*V)^2 := by
    symm
    apply Int.eq_of_mul_eq_mul_right hB0
    calc
      (A:Int)*(M*V)^2*(B:Int) = ((A:Int)*(B:Int)*M^2)*V^2 := by grind
      _ = (c^2*N*S*L^2)*V^2 := by rw [chord]
      _ = c^2*N*L^2*(S*V^2) := by grind
      _ = N*(c*U*L)^2*(B:Int) := by rw [tangent]; grind
  exact positive_square_ratio_of_eq hA hN den er

/-- Saturation arithmetic with strictly fewer geometric hypotheses than
a global Kummer-map proof. A,C describe x(R)=2+22C/A. S/B is the
finite, nonroot x(R-T), realized as a tangent double of (X/Z,Y/W).
The two chord equalities are the one line through R and -T evaluated
at e=0 and e=-20. In applications integrality of the B0,W0 abscissae
can be supplied without a formal group by the infinity-kernel module. -/
theorem zero_slope_of_chord_and_double {A B : Nat}
    {C X Z Y W S M0 L0 M20 L20 B0 W0 : Int}
    (hA : 0 < A) (hB : 0 < B) (co : Int.gcd A C=1)
    (hz : Z≠0) (hy : Y≠0) (h0S : S≠0) (h20S : S+20*(B:Int)≠0)
    (h1N : (A:Int)+C≠0) (h11N : (A:Int)+11*C≠0)
    (hL0 : L0≠0) (hL20 : L20≠0)
    (curve : Cubic 9 20 X Z Y W)
    (dbl : DoublesTo 9 20 X Z S B)
    (chord0 : (A:Int)*(B:Int)*M0^2=2^2*((A:Int)+11*C)*S*L0^2)
    (chord20 : (A:Int)*(B:Int)*M20^2=22^2*((A:Int)+C)*(S+20*(B:Int))*L20^2)
    (intR : (A:Int)*B0=2*((A:Int)+11*C))
    (intRU : ((A:Int)+11*C)*W0=90*(A:Int)) : C=0 := by
  obtain ⟨u0,v0,hv0,e0⟩ := tangent_square hz hy curve dbl
  obtain ⟨curve20,dbl20⟩ := tangent_shift20 curve dbl
  obtain ⟨u20,v20,hv20,e20⟩ := tangent_square hz hy curve20 dbl20
  have s0 := ratio_from_chord hA hB h11N h0S (by decide : (2:Int)≠0) hv0 hL0 e0 chord0
  have s20 := ratio_from_chord hA hB h1N h20S (by decide : (22:Int)≠0) hv20 hL20 e20 chord20
  exact integral_kummer_slope_zero hA co s20 s0 intR intRU

end StrongRudin.Quartet.Pilot01211.SecantSaturation

#print axioms StrongRudin.Quartet.Pilot01211.SecantSaturation.tangent_square
#print axioms StrongRudin.Quartet.Pilot01211.SecantSaturation.tangent_shift20
#print axioms StrongRudin.Quartet.Pilot01211.SecantSaturation.ratio_from_chord
#print axioms StrongRudin.Quartet.Pilot01211.SecantSaturation.zero_slope_of_chord_and_double
