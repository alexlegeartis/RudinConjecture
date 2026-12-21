import StrongRudin.QuartetHeight
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace StrongRudin.Quartet.Addition

/-- If the diagonal polynomial represents the tangent doubling of an
affine point with nonzero ordinate, the resulting abscissa is a square.
The hypothesis states the diagonal relation; it does not assume that
an arbitrary point is reached by this formula. -/
theorem tangent_abscissa_isSquare {u v x y t : ℚ}
    (hy : y ^ 2 = cubic u v x) (hn : y ≠ 0)
    (hd : poly u v x 1 x 1 t = 0) : IsSquare t := by
  rw [diagonal] at hd
  simp only [mul_one, one_pow] at hd
  have hprod : 4*x*(x+u)*(x+v) = 4*y^2 := by
    rw [hy]
    unfold cubic
    ring
  rw [hprod] at hd
  have hsq : (x^2-u*v)^2 = (2*y)^2*t := by
    calc
      (x^2-u*v)^2 = 4*y^2*t := sub_eq_zero.mp hd
      _ = (2*y)^2*t := by ring
  refine ⟨(x^2-u*v)/(2*y), ?_⟩
  symm
  rw [← pow_two, div_pow, div_eq_iff (pow_ne_zero 2 (mul_ne_zero (by norm_num) hn))]
  rw [hsq, mul_comm]

/-- The pilot row (0,1,2,11) has actual affine point (2,22) on
y²=x(x+9)(x+20), with nonsquare abscissa. Therefore the diagonal
doubling relation cannot lead to that point from a rational affine
point with nonzero ordinate. -/
theorem pilot_01211_tangent_obstruction :
    (22 : ℚ)^2 = cubic 9 20 2 ∧
    ¬ ∃ x y : ℚ, y≠0 ∧ y^2=cubic 9 20 x ∧ poly 9 20 x 1 x 1 2=0 := by
  constructor
  · norm_num [cubic]
  · rintro ⟨x,y,hn,hy,hd⟩
    have ht : IsSquare (2:ℚ) := tangent_abscissa_isSquare hy hn hd
    obtain ⟨z, hz⟩ := ht
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hv : padicValRat 2 (2:ℚ) = 1 := padicValRat.self (by decide)
    rw [← pow_two] at hz
    rw [hz, padicValRat.pow] at hv
    norm_num at hv
    omega

end StrongRudin.Quartet.Addition

#print axioms StrongRudin.Quartet.Addition.tangent_abscissa_isSquare
#print axioms StrongRudin.Quartet.Addition.pilot_01211_tangent_obstruction
