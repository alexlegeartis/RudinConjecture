import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact algebra in the five-hit argument. These lemmas use the first-order
inequality and averaged local estimates as explicit inputs where indicated. -/
namespace StrongRudin

theorem pivot_identity {F : Type*} [Field F] (x y b q d e : F)
    (hd : d ≠ 0) (he : e ≠ 0) (hx : x^2 = b^2/d-q) (hy : y^2 = b^2/e-q) :
    (x-y)*(x+y) = b^2*(e-d)/(d*e) := by
  rw [show (x-y)*(x+y) = x^2-y^2 by ring,hx,hy]
  field_simp
  ring

theorem plucker {F : Type*} [Field F] (x y z u : F) :
    (x-y)*(z-u)+(x-u)*(y-z) = (x-z)*(y-u) := by ring

theorem fourth_identity {F : Type*} [Field F] (t : F) (h : t+1 ≠ 0) :
    2*(t^2+1)/(t+1)^2 - 1 = (t-1)^2/(t+1)^2 := by
  field_simp
  ring

/-- Average over the four choices above 1, reached with probability 1/12. -/
theorem odd_surplus (w : ℝ) :
    (1/12:ℝ) * ((1/2)*0.710*(2*w) + (1/2)*0.729*(4*w)) -
      (2/3)*((1/12)*((1/2)*(2*w)+(1/2)*(4*w))) = 0.014*w := by ring

/-- When the initial width is integral, the first two labels cost at
most 3/4. Above 1 the two zeros, pole and remaining marked branch cost
at most 3/4, 3/4, 1/2 and 1. The second equality averages one collision. -/
theorem odd_charge :
    (2/3:ℝ)*(3/4) + (1/3)*(2*(3/4) + 1/2 + 1)/4 = 3/4 ∧
    (2/5:ℝ)*(1/2) + (3/5)*(1/2)*(3/4) = 17/40 := by
  norm_num

theorem contact_mass (u R w : ℝ) (hw : 0 ≤ w)
    (hs : 2*u > R → 3/8*(4*u-R) ≤ w) (hR : 0 ≤ R) :
    1.5*(u-R/2) ≤ w := by
  rcases lt_or_ge R (2*u) with h|h
  · linarith [hs h]
  · linarith

/-- Insert the local estimates in the symmetric height formula.
A is the final mean log norm at infinity. B is the dyadic gain minus
twice the dyadic log norm. G is the odd gain net of symmetric heights.
V, v and L denote log V, its dyadic part and log L. -/
theorem five_hit (X M V L v A B G : ℝ)
    (spec : G + B + X + (V-v)/20 ≤ 2*A - 0.7)
    (odd : 0.021*(X-V/5) - (17/40)*(V-v) ≤ G)
    (dyadic : -(17/4)*Real.log 2 ≤ B)
    (even : 5*Real.log 2 ≤ v) (hv : 0 ≤ V)
    (arch : A ≤ (2*M+L+0.72)/4 + (3/2)*1.19) :
    0.021*X ≤ 0.38*V + L/2 + (M-X) + 4.88 := by
  linarith [Real.log_two_lt_d9]

/-- Average of five_hit, given the bounds for the mean log product,
mean log span and mean increment. -/
theorem average_five {W X V L U A r : ℝ}
    (hx : W/2 ≤ X) (h₅ : 0.021*X ≤ 0.38*V + L/2 + A + 4.88)
    (hv : V ≤ 10*U - (15*Real.log 2 - 2*Real.log 3))
    (hl : L ≤ U) (ha : A ≤ r) :
    0.021*W/2 ≤ 4.3*U + 1.77 + r := by
  linarith [Real.log_two_gt_d9, Real.log_three_lt_d9]

end StrongRudin
