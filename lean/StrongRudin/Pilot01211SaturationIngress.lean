import StrongRudin.Pilot01211Finite

/-! The exact arithmetic between the Kummer ratios of the actual pilot
point and the already certified endpoint exclusion. This module does not
assume that A and A+11C are squares or that they divide the constants. -/
namespace StrongRudin.Quartet.Pilot01211.SaturationIngress

open Finite

/-- A positive rational-square witness, stated only as an integer
equation. It does not require the witnessing fraction to be reduced. -/
def PositiveSquareRatio (N : Int) (A : Nat) : Prop :=
  0 < N ∧ ∃ u v : Nat, 0 < v ∧ N*(v:Int)^2=(A:Int)*(u:Int)^2

private theorem ratio_equation_toNat {N : Int} {A u v : Nat} (hn : 0 < N)
    (e : N*(v:Int)^2=(A:Int)*(u:Int)^2) : N.toNat*v^2=A*u^2 := by
  apply Int.natCast_inj.mp
  rw [Int.natCast_mul,Int.natCast_mul,Int.natCast_pow,Int.natCast_pow,
    Int.toNat_of_nonneg (by omega)]
  exact e

/-- The denominator of a positive reduced fraction which is a rational
square must already be an integral square. The input root can use
arbitrary numerator and denominator. -/
theorem reduced_denominator_square {A N u v : Nat}
    (hA : 0 < A) (hv : 0 < v) (co : Nat.Coprime A N)
    (e : N*v^2=A*u^2) : ∃ r : Nat, 0 < r ∧ A=r^2 := by
  let g := Nat.gcd u v
  have g0 : 0 < g := Nat.gcd_pos_of_pos_right u hv
  obtain ⟨u',v',couv,hu,hv'⟩ := Nat.exists_coprime u v
  change u=u'*g at hu
  change v=v'*g at hv'
  have eq : N*v'^2=A*u'^2 := by
    apply Nat.mul_right_cancel (Nat.pow_pos g0 : 0 < g^2)
    rw [hu,hv'] at e
    grind
  have hA_v : A ∣ v'^2 := co.dvd_of_dvd_mul_left (by rw [eq]; exact Nat.dvd_mul_right ..)
  have hv_A : v'^2 ∣ A := (couv.symm.pow 2 2).dvd_of_dvd_mul_right
    (by rw [← eq]; exact Nat.dvd_mul_left ..)
  have ee : A=v'^2 := Nat.dvd_antisymm hA_v hv_A
  have hpos : 0 < v' := by
    by_cases h : v'=0
    · simp [h] at ee
      omega
    · omega
  exact ⟨v',hpos,ee⟩

/-- A positive integer which is a rational square is an integer square,
in cross-multiplied form. No factorization or primality theorem is used. -/
theorem square_of_squared_multiple {D u v : Nat} (hD : 0 < D) (hv : 0 < v)
    (he : D*v^2=u^2) : ∃ s : Nat, 0 < s ∧ D=s^2 := by
  have dv : v^2 ∣ u^2 := by rw [← he]; exact Nat.dvd_mul_left ..
  obtain ⟨s,hs⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp dv
  have ee : D=s^2 := by
    apply Nat.mul_right_cancel (Nat.pow_pos hv : 0 < v^2)
    rw [hs] at he
    grind
  have s0 : 0 < s := by
    by_cases hz : s=0
    · simp [hz] at ee
      omega
    · omega
  exact ⟨s,s0,ee⟩

/-- These are the actual two Kummer ratios used in the analytic proof:
(x+20)/22=(A+C)/A and x/2=(A+11C)/A. -/
theorem slope_square_endpoints {A : Nat} {C : Int}
    (hA : 0 < A) (hco : Int.gcd A C=1)
    (h1 : PositiveSquareRatio ((A:Int)+C) A)
    (h11 : PositiveSquareRatio ((A:Int)+11*C) A) :
    ∃ r s : Nat, 0 < r ∧ 0 < s ∧
      (A:Int)=(r:Int)*(r:Int) ∧ (A:Int)+11*C=(s:Int)*(s:Int) := by
  let N := (A:Int)+C
  let D := (A:Int)+11*C
  obtain ⟨hN,u,v,hv,e⟩ := h1
  obtain ⟨hD,u',v',hv',e'⟩ := h11
  change 0 < N at hN
  change 0 < D at hD
  have hcI : Int.gcd A N=1 := by
    dsimp [N]
    rw [Int.gcd_self_add_right,hco]
  have hcN := Int.toNat_of_nonneg (show 0 ≤ N by omega)
  have hcNat : Nat.Coprime A N.toNat := by
    rw [← hcN] at hcI
    simpa only [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast] using hcI
  obtain ⟨r,hr,er⟩ := reduced_denominator_square hA hv hcNat
    (ratio_equation_toNat hN e)
  have eqD := ratio_equation_toNat hD e'
  rw [er] at eqD
  have eqS : D.toNat*v'^2=(r*u')^2 := by grind
  have D0 : 0 < D.toNat := by omega
  obtain ⟨s,hs,es⟩ := square_of_squared_multiple D0 hv' eqS
  refine ⟨r,s,hr,hs,?_,?_⟩
  · have ec := congrArg (fun m : Nat => (m:Int)) er
    rw [Int.natCast_pow] at ec
    grind
  · have ec := congrArg (fun m : Nat => (m:Int)) es
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ D),Int.natCast_pow] at ec
    change D=(s:Int)*(s:Int)
    grind

private theorem cancel_int_dvd {A C N : Int} (h : Int.gcd A C=1) (hd : A ∣ N*C) :
    A ∣ N := by
  have hcd : A ∣ C*N := by simpa only [Int.mul_comm N C] using hd
  have ht := (Int.dvd_gcd_mul_iff_dvd_mul (k:=A) (n:=C) (m:=N)).mpr hcd
  rw [h] at ht
  simpa using ht

/-- The two already integral abscissae are B=x(R)=2(A+11C)/A and
W=x(R+U0)=90A/(A+11C), where U0=(0,0). They force the exact divisors
needed by the existing endpoint certificate. -/
theorem translated_integral_divisors {A C B W : Int}
    (hco : Int.gcd A C=1)
    (hB : A*B=2*(A+11*C)) (hW : (A+11*C)*W=90*A) :
    A ∣ 22 ∧ A+11*C ∣ 990 := by
  have hA : A ∣ 22*C := ⟨B-2,by grind⟩
  have hD : A+11*C ∣ 990*C := ⟨90-W,by grind⟩
  have hcoD : Int.gcd (A+11*C) C=1 := by rw [Int.gcd_add_mul_right_left,hco]
  exact ⟨cancel_int_dvd hco hA,cancel_int_dvd hcoD hD⟩

/-- Fully checked arithmetic saturation on the actual slope of R.
The only geometric inputs are two square-ratio witnesses and the
integrality of the two translated x-coordinates. The previously
verified finite endpoint theorem is applied, not recomputed. -/
theorem integral_kummer_slope_zero {A : Nat} {C B W : Int}
    (hA : 0 < A) (hco : Int.gcd A C=1)
    (h1 : PositiveSquareRatio ((A:Int)+C) A)
    (h11 : PositiveSquareRatio ((A:Int)+11*C) A)
    (hB : (A:Int)*B=2*((A:Int)+11*C)) (hW : ((A:Int)+11*C)*W=90*(A:Int)) :
    C=0 := by
  obtain ⟨r,s,hr,hs,re,se⟩ := slope_square_endpoints hA hco h1 h11
  obtain ⟨dr,ds⟩ := translated_integral_divisors hco hB hW
  have divr : r*r ∣ 22 := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_mul,← re]
    exact dr
  have divs : s*s ∣ 990 := by
    apply Int.natCast_dvd_natCast.mp
    rw [Int.natCast_mul,← se]
    exact ds
  exact endpoint_forces_zero hr hs re se divr divs

end StrongRudin.Quartet.Pilot01211.SaturationIngress

#print axioms StrongRudin.Quartet.Pilot01211.SaturationIngress.reduced_denominator_square
#print axioms StrongRudin.Quartet.Pilot01211.SaturationIngress.square_of_squared_multiple
#print axioms StrongRudin.Quartet.Pilot01211.SaturationIngress.slope_square_endpoints
#print axioms StrongRudin.Quartet.Pilot01211.SaturationIngress.translated_integral_divisors
#print axioms StrongRudin.Quartet.Pilot01211.SaturationIngress.integral_kummer_slope_zero
