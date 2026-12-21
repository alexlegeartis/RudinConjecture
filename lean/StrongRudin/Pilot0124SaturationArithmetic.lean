import Lean

namespace StrongRudin.Quartet.Pilot0124.SaturationArithmetic

/-- An integral translated x-coordinate forces its physical denominator
to divide the product of gaps. Coprimality is carried by a Bézout identity. -/
theorem divisor_of_integral_translation (A C i gap t u v : Int)
    (bezout : u*A+v*C=1)
    (eq : (A+i*C)*t=C*gap) :
    A+i*C ∣ gap := by
  refine ⟨u*gap+(v-u*i)*t,?_⟩
  grind

private theorem square_le_eight (r : Int) (h₀ : 0<r*r) (h₈ : r*r≤8) :
    r*r=1 ∨ r*r=4 := by
  have no3 (x : Int) (X : x*x≤8) : x<3 := by
    apply Int.lt_of_not_ge
    intro h
    have p := Int.mul_le_mul_of_nonneg_right h (by decide : (0:Int)≤3)
    have z := Int.mul_le_mul_of_nonneg_left h (by omega : 0≤x)
    omega
  have l := no3 r h₈
  have neg : (-r)*(-r) = r*r := by grind
  have u := no3 (-r) (neg ▸ h₈)
  have ls : r= -2 ∨ r= -1 ∨ r=0 ∨ r=1 ∨ r=2 := by omega
  rcases ls with e|e|e|e|e <;> subst r <;> first | decide | exact False.elim ((by decide : ¬ (0:Int)<0) h₀)

private theorem square_le_three (r : Int) (h₀ : 0<r*r) (h₃ : r*r≤3) :
    r*r=1 := by
  rcases square_le_eight r h₀ (by omega) with h|h <;> omega

/-- Finite final obstruction for an odd divisor of T on the 0124 pilot:
the first two translated gaps already force the signed step to vanish or
make the third term nonpositive. This does not assert that division
points have integral translates; that is the local group-law input. -/
theorem no_positive_square_divisor_profile {A C r s : Int}
    (hA : 0<A) (hA1 : 0<A+C) (hA2 : 0<A+2*C)
    (rs : A=r*r) (ss : A+C=s*s)
    (div0 : A∣8) (div1 : A+C∣3) (ne : C≠0) :
    False := by
  have leap := Int.le_of_dvd (by decide : (0:Int)<8) div0
  have endp := Int.le_of_dvd (by decide : (0:Int)<3) div1
  have u := square_le_eight r (rs ▸ hA) (rs ▸ leap)
  have v := square_le_three s (ss ▸ hA1) (ss ▸ endp)
  omega

end StrongRudin.Quartet.Pilot0124.SaturationArithmetic

#print axioms StrongRudin.Quartet.Pilot0124.SaturationArithmetic.divisor_of_integral_translation
#print axioms StrongRudin.Quartet.Pilot0124.SaturationArithmetic.no_positive_square_divisor_profile
