import StrongRudin.Local

/-! Scalar part of the two-layer specialization. The geometric contact
bound and the stable spectral inequality remain separate inputs. -/
namespace StrongRudin
open Real

/-- If the distinguished flag has more than half the total mass, the
contact estimate for that one flag suffices. Here a is its active contact,
b the sum for the two other flags and gain the total weighted gain. -/
theorem heavy_flag {a b h gain : ℝ}
    (contact : a ≤ h + log (4/3) / 4)
    (heavy : (5/7:ℝ)*a > 2*(1-1/(9/5:ℝ)) + (5/7:ℝ)*b)
    (major : gain ≤ a+b) :
    gain < 2*h - 0.7 := by
  have hb := log_le_sub_one_of_pos (show (0:ℝ) < 4 / 3 by norm_num)
  linarith

/-- A rational mark with an active prime has no more than half the mass. -/
theorem rational_mark_balance {mass : ℝ}
    (active : (5/7:ℝ)*(2*log 3) ≤ mass) :
    2*(1-1/(9/5:ℝ)) < mass := by
  linarith [log_three_gt_d9]

/-- If no weight is active, the primitive rational height bound suffices. -/
theorem rational_mark_zero {h gain : ℝ}
    (height : log 12 / 2 ≤ 2*h) (inactive : gain ≤ 0) :
    gain ≤ 2*h - 0.7 := by
  rw [show (12:ℝ) = 2^2*3 by norm_num, log_mul (by norm_num) (by norm_num),
      log_pow] at height
  norm_num at height
  linarith [log_two_gt_d9, log_three_gt_d9]

end StrongRudin
