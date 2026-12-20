
import Mathlib.Tactic.NormNum
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
open scoped Nat

namespace StrongRudin
private def res (x : ℤ) : Fin 4 :=
  ⟨(x % 4).toNat, by omega⟩
private def w (x y : Fin 4) : ℤ :=
  if x = y then 4 else if x.val % 2 = y.val % 2 then 2 else 1
private def prod10 {α β : Type} [Mul β] (f : α → α → β) (a b c d e : α) :=
  f a b * f a c * f a d * f a e * f b c * f b d * f b e * f c d * f c e * f d e
private theorem weighted_div : ∀ a b c d e : Fin 4, (32 : ℤ) ∣ prod10 w a b c d e := by decide
private theorem w_div (a b : ℤ) : w (res a) (res b) ∣ a - b := by
  unfold w
  split
  next h =>
    have hh := congrArg Fin.val h
    change (a % 4).toNat = (b % 4).toNat at hh
    omega
  next _ =>
    split
    next h =>
      change (a % 4).toNat % 2 = (b % 4).toNat % 2 at h
      omega
    next _ => exact one_dvd _
theorem five_hit_vandermonde_dvd (a b c d e : ℤ) :
    (32 : ℤ) ∣ prod10 (· - ·) a b c d e := by
  apply dvd_trans (weighted_div (res a) (res b) (res c) (res d) (res e))
  unfold prod10
  repeat' first | apply mul_dvd_mul | apply w_div


def fiveHitProduct (a b c d e : ℤ) : ℕ :=
  prod10 (fun x y : ℤ => (x - y).natAbs) a b c d e

theorem five_hit_product_dvd (a b c d e : ℤ) : 32 ∣ fiveHitProduct a b c d e := by
  have h := Int.natAbs_dvd_natAbs.mpr (five_hit_vandermonde_dvd a b c d e)
  simpa only [fiveHitProduct, prod10, Int.natAbs_mul, show (32 : ℤ).natAbs = 32 by rfl] using h

def oddComplement (V : ℕ) := V / 2 ^ V.factorization 2
theorem odd_complement_le_div32 {V : ℕ} (h : 32 ∣ V) :
    oddComplement V ≤ V / 32 := by
  have hd : (2 : ℕ) ^ 5 ∣ V := h
  have he := Nat.ordCompl_div_pow_of_dvd 5 Nat.prime_two hd
  change ordCompl[2] V ≤ _
  rw [← he]
  exact Nat.ordCompl_le (V / 32) 2

theorem log_odd_complement_le {V : ℕ} (hV : V ≠ 0) (h : 32 ∣ V) :
    Real.log (oddComplement V : ℝ) ≤ Real.log (V : ℝ) - 5 * Real.log 2 := by
  have hle := odd_complement_le_div32 h
  have hmul : oddComplement V * 32 ≤ V :=
    (Nat.mul_le_mul_right 32 hle).trans (Nat.div_mul_le_self V 32)
  have hR : (oddComplement V : ℝ) * 32 ≤ (V : ℝ) := by exact_mod_cast hmul
  have hpos : 0 < (oddComplement V : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hV (Nat.ordCompl_dvd V 2))
  have hlog := Real.log_le_log (mul_pos hpos (by norm_num : (0 : ℝ) < 32)) hR
  rw [Real.log_mul hpos.ne' (by norm_num), show (32:ℝ) = 2 ^ (5 : ℕ) by norm_num,
    Real.log_pow] at hlog
  norm_num at hlog
  linarith only [hlog]
theorem five_hit_log_odd_complement_le (a b c d e : ℤ)
    (hV : fiveHitProduct a b c d e ≠ 0) :
    Real.log (oddComplement (fiveHitProduct a b c d e) : ℝ) ≤
      Real.log (fiveHitProduct a b c d e : ℝ) - 5 * Real.log 2 :=
  log_odd_complement_le hV (five_hit_product_dvd a b c d e)
theorem five_hit_scalar_488 (a b c d e : ℤ)
    (hV : fiveHitProduct a b c d e ≠ 0) {X L xstar : ℝ}
    (h : 0.021 * (X - Real.log (fiveHitProduct a b c d e : ℝ) / 5) ≤
      (3 / 8) * Real.log (oddComplement (fiveHitProduct a b c d e) : ℝ)
      + xstar - X + (L + 0.72) / 2 + 3 * 1.19 + (17 / 4) * Real.log 2 - 0.7) :
    0.021 * X ≤ 0.38 * Real.log (fiveHitProduct a b c d e : ℝ) + L / 2 + xstar - X + 4.88 := by
  have hn : 1 ≤ (fiveHitProduct a b c d e : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero hV
  have hv := Real.log_nonneg hn
  have ho := five_hit_log_odd_complement_le a b c d e hV
  linarith only [hv, ho, h, Real.log_two_lt_d9]
#print axioms StrongRudin.five_hit_scalar_488
#print axioms StrongRudin.five_hit_product_dvd
#print axioms StrongRudin.log_odd_complement_le
end StrongRudin
