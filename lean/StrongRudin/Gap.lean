import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The large-K comparison, with no iteration in the logarithm of the step.
The paper uses concavity on [5,11.7]. We give a rational certificate for the
same comparison, including the square-root term. -/
namespace StrongRudin

/-- With x = (log q - 1) / K the normalized determinant expression is
a - b/x - (c √x + d)/x². The bounds on a,b,c,d come from the prime sums
and the monotonicity calculation at K = 220. -/
theorem determinant_gap {x a b c d : ℝ}
    (hx : 5 ≤ x) (hx' : x ≤ 11.7)
    (ha : 13.8 ≤ a) (hb : b ≤ 21) (hc : c ≤ 9) (hd : d ≤ 8) :
    x < a - b/x - (c*Real.sqrt x + d)/x^2 := by
  have xpos : 0 < x := by linarith
  have hs : 6*Real.sqrt x ≤ x+9 := by
    nlinarith [sq_nonneg (Real.sqrt x - 3), Real.sq_sqrt xpos.le]
  have hpoly : 0 < x^2 - 2.1*x - 2.07 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hx) xpos.le]
  have hprod := mul_nonneg (sub_nonneg.mpr hx') hpoly.le
  have cubic : x^3 + 22.5*x + 21.5 < 13.8*x^2 := by linarith
  have h₁ := mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg x)
  have h₂ := mul_le_mul_of_nonneg_right hb xpos.le
  have h₃ := mul_le_mul_of_nonneg_right ha (sq_nonneg x)
  field_simp
  nlinarith

/-- Reduction to a compact interval, before any sign determinant is used. -/
theorem large_range {K W : ℝ} (hk : 220 ≤ K)
    (hp : 5*K + 1 ≤ W) (hu : W < 2565 + 2*max 0 (K-220)) :
    K < 1000 ∧ 5 ≤ (W-1)/K ∧ (W-1)/K ≤ 11.7 := by
  rw [max_eq_right (by linarith : 0 ≤ K-220)] at hu
  have h : 0 < K := by linarith
  exact ⟨by linarith, (le_div_iff₀ h).mpr (by linarith),
    (div_le_iff₀ h).mpr (by linarith)⟩

end StrongRudin
