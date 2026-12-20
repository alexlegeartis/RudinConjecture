import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Scalar comparisons in Sections 3 and 5. All logarithms are natural. -/
namespace StrongRudin
open Real

/-- After averaging over consecutive windows of five hits. -/
noncomputable def windowRate (K : ℝ) : ℝ :=
  4.3 * log (3*K^2/(2*(K-5))) + 1.77 + log (3*K^2/8)/(K-5)

/-- One tangent at 384 for both ranges of K. -/
theorem spectral_envelope {K W : ℝ} (hk : 13 ≤ K)
    (h : 0.021*W/2 ≤ windowRate K) : 3*W < 32*max K 249 := by
  unfold windowRate at h
  have hp : 0 < K := by linarith
  have hkp : 0 < K - 5 := by linarith
  have hu : 3*K^2/(2*(K-5)) ≤ 384*(max K 249)/249 := by
    apply (div_le_iff₀ (by positivity)).mpr
    rcases le_total K 249 with he | he
    · rw [max_eq_right he]
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr he)]
    · rw [max_eq_left he]
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr he)]
  have hc : log 384 < 5.951 := by
    rw [show (384:ℝ) = 3*2^7 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
    linarith [log_two_lt_d9, log_three_lt_d9]
  have hu' := log_le_sub_one_of_pos (by positivity : 0 < (3*K^2/(2*(K-5)))/384)
  rw [log_div (by positivity) (by norm_num)] at hu'
  have hy : log (3*K^2/8)/(K-5) < 0.52 := by
    apply (div_lt_iff₀ hkp).mpr
    have h₁ : 3*K^2/8 ≤ 2^6*(K/13)^2 := by nlinarith [sq_nonneg K]
    have h₂ := log_le_log (by positivity) h₁
    rw [log_mul (by norm_num) (by positivity), log_pow, log_pow] at h₂
    norm_num at h₂
    linarith [log_two_lt_d9, log_le_sub_one_of_pos (by positivity : 0 < K/13)]
  linarith [le_max_right K (249:ℝ)]

/-- The 4000 bit cutoff also covers the endpoint K=249. -/
theorem step_cap {q : ℤ} (h : 3 * log (q:ℝ) < 32*249) : q ≤ (2:ℤ)^4000 := by
  by_contra! bad
  have cast_power (n : ℕ) (hn : (2:ℤ)^n < q) : (2:ℝ)^n < (q:ℝ) := by exact_mod_cast hn
  have hr := cast_power 4000 bad
  have hh := log_lt_log (by positivity) hr
  rw [log_pow] at hh
  norm_num at hh
  linarith [log_two_gt_d9]

end StrongRudin
