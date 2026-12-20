import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! The two scalar comparisons in the proof. No enumeration of K is needed. -/
namespace StrongRudin
open Real

/-- The determinant gives (x - 7)^2 ≥ 24 on an interval where it is smaller. -/
theorem determinant_gap {x : ℝ} (hl : 5 ≤ x) (hu : x ≤ 11.8) :
    x + 25/x < 14 := by
  have pos : 0 < x := by linarith
  have sq : (x-7)^2 < 24 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]
  field_simp
  linarith

theorem large_range {K W : ℝ} (hk : 220 ≤ K)
    (hp : 5*K + 1 ≤ W) (hu : W < 2150 + 2*K) :
    K < 720 ∧ 5 ≤ (W-1)/K ∧ (W-1)/K ≤ 11.8 := by
  have h : 0 < K := by linarith
  exact ⟨by linarith, (le_div_iff₀ h).mpr (by linarith),
    (div_le_iff₀ h).mpr (by linarith)⟩

private theorem log_anchors :
    log 100 < 4.606 ∧ log 1350 < 7.3 ∧ log 310 < 5.738 := by
  have h := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 310/(2^6*5))
  rw [log_div (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
      log_pow] at h
  rw [show (100:ℝ) = 2^2*5^2 by norm_num, show (1350:ℝ) = 2*3^3*5^2 by norm_num,
      log_mul (by norm_num) (by norm_num), log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num), log_pow, log_pow, log_pow]
  norm_num at h ⊢
  refine ⟨?_, ?_, ?_⟩ <;> linarith [log_two_lt_d9, log_three_lt_d9, log_five_lt_d9]

/-- U is the bound on the mean span and Y bounds the full progression. -/
noncomputable def windowRate (K : ℝ) : ℝ :=
  0.3792*(10*log (3*K^2/(2*(K-5))) - 7.9) +
    log (3*K^2/(2*(K-5)))/2 + log (3*K^2/8)/(K-5) + 4.89

/-- Tangents to the logarithm replace a finite table and a derivative test. -/
theorem spectral_envelope {K W : ℝ} (hk : 13 ≤ K)
    (h : 0.021*W/2 ≤ windowRate K) : W < 2150 + 2*K := by
  unfold windowRate at h
  have hp : 0 < K := by linarith
  have hkp : 0 < K - 5 := by linarith
  obtain ⟨ha, hb, hc⟩ := log_anchors
  rcases le_total K 60 with hsmall | hlarge
  · have hu : 3*K^2/(2*(K-5)) ≤ 100 := by
      apply (div_le_iff₀ (by positivity)).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hsmall)]
    have hy : 3*K^2/8 ≤ 1350 := by nlinarith
    have hu' := log_le_log (by positivity) hu
    have hy' : log (3*K^2/8)/(K-5) ≤ 7.3/8 := by
      rw [div_le_iff₀ hkp]
      linarith [log_le_log (by positivity) hy]
    linarith
  · have hu : 3*K^2/(2*(K-5)) ≤ 3*K/2+9 := by
      apply (div_le_iff₀ (by positivity)).mpr
      linarith
    have hu' := log_le_sub_one_of_pos (by positivity : 0 < (3*K^2/(2*(K-5)))/310)
    rw [log_div (by positivity) (by norm_num)] at hu'
    have hy := log_le_sub_one_of_pos (by positivity : 0 < K/60)
    have hy' : log (3*K^2/8)/(K-5) ≤ 0.14 := by
      rw [div_le_iff₀ hkp, show 3*K^2/8 = 1350*(K/60)^2 by ring,
          log_mul (by norm_num) (by positivity), log_pow]
      norm_num
      linarith
    linarith

end StrongRudin
