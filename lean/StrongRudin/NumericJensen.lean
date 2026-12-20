import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- Jensen scalar leaf: check_spectral.py 7c57014 lines 185–186,
preprint/strong-rudin/strong-rudin.tex line 309. No Jensen dependency.
Verified via lake env lean --stdin, Lean v4.33.1,
Mathlib 0df444a360eaa60ab8c11dca51a86af692955474. -/
namespace StrongRudin.Numeric

theorem jensen_log_four_terms :
    4 * Real.log 4 + 3 * Real.log (4 / 2) + 2 * Real.log (4 / 3) + Real.log (4 / 4)
      = Real.log ((2 : ℝ) ^ (15 : ℕ) / 9) := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_div (by norm_num : (4:ℝ) ≠ 0) (by norm_num : (3:ℝ) ≠ 0),
      Real.log_div (by norm_num : ((2 : ℝ)^ (15 : ℕ)) ≠ 0)
        (by norm_num : (9 : ℝ) ≠ 0), Real.log_pow, h4, h9]
  norm_num
  linarith

theorem jensen_log_gt_819 :
    (819 / 100 : ℝ) < Real.log ((2 : ℝ) ^ (15 : ℕ) / 9) := by
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    rw [show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  rw [Real.log_div (by norm_num) (by norm_num), Real.log_pow, h9]
  have h2 := Real.log_two_gt_d9
  have h3 := Real.log_three_lt_d9
  norm_num
  linarith only [h2, h3]

#print axioms jensen_log_four_terms
#print axioms jensen_log_gt_819
end StrongRudin.Numeric
