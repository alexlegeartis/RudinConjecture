import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace StrongRudin
open scoped BigOperators
open Finset

theorem shift_sum_le_total (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) {m w j : ℕ}
    (hj : j ≤ w) : (∑ i ∈ range m, g (i+j)) ≤ ∑ i ∈ range (m+w), g i := by
  calc
    (∑ i ∈ range m, g (i+j)) = ∑ i ∈ (range m).image (· + j), g i := by
      rw [sum_image]
      intro a _ b _ h
      change a+j = b+j at h
      omega
    _ ≤ ∑ i ∈ range (m+w), g i := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨k, hk, rfl⟩ := mem_image.mp hi
        have hk' := mem_range.mp hk
        exact mem_range.mpr (by omega)
      · intro i _ _
        exact hg i

theorem total_lag_distances_le (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) {m j : ℕ}
    (hj : j ≤ 4) : (∑ i ∈ range m, ∑ k ∈ range j, g (i+k)) ≤
      (j : ℝ) * (∑ i ∈ range (m+3), g i) := by
  rw [sum_comm]
  calc
    (∑ k ∈ range j, ∑ i ∈ range m, g (i + k)) ≤
        ∑ _k ∈ range j, ∑ i ∈ range (m+3), g i := by
      apply sum_le_sum
      intro k hk
      have hk' := mem_range.mp hk
      exact shift_sum_le_total g hg (by omega : k ≤ 3)
    _ = _ := by simp

theorem total_window_log_increment_le
    (g : ℕ → ℝ) (hg : ∀ i, 0 ≤ g i) (m : ℕ) :
    (∑ i ∈ range m,
      (((1:ℝ)/5) * g i + ((2:ℝ)/5) * g (i+1) +
      ((3:ℝ)/5) * g (i+2) + ((4:ℝ)/5) * g (i+3))) ≤
      2 * ∑ i ∈ range (m+3), g i := by
  have h0 := shift_sum_le_total g hg (m := m) (w := 3) (j := 0) (by decide)
  have h1 := shift_sum_le_total g hg (m := m) (w := 3) (j := 1) (by decide)
  have h2 := shift_sum_le_total g hg (m := m) (w := 3) (j := 2) (by decide)
  have h3 := shift_sum_le_total g hg (m := m) (w := 3) (j := 3) (by decide)
  simp only [add_zero] at h0
  simp only [sum_add_distrib, ← mul_sum]
  linarith only [h0,h1,h2,h3]

theorem consecutive_differences_telescope (x : ℕ → ℝ) (i j : ℕ) :
    (∑ k ∈ range j, (x (i+k+1) - x (i+k))) = x (i+j) - x i := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ, ih]
    have h : i + j.succ = i+j+1 := by omega
    rw [h]
    ring

theorem total_positions_at_lag_le (x : ℕ → ℝ) (hx : Monotone x)
    {m j : ℕ} (hj : j ≤ 4) :
    (∑ i ∈ range m, (x (i+j) - x i)) ≤ j * (x (m+3) - x 0) := by
  let g := fun i => x (i+1) - x i
  have hg : ∀ i, 0 ≤ g i := fun i => sub_nonneg.mpr (hx (by omega))
  have hh := total_lag_distances_le g hg (m := m) (j := j) hj
  have ht (i j : ℕ) : (∑ k ∈ range j, g (i+k)) = x (i+j) - x i :=
    consecutive_differences_telescope x i j
  simp only [ht, show (∑ k ∈ range (m+3), g k) = x (m+3) - x 0 by
    simpa only [zero_add] using ht 0 (m+3)] at hh
  exact hh

private theorem one_window_increment (a b c d e : ℝ) :
    e - (a+b+c+d+e)/5 =
      (b-a)/5 + 2/5*(c-b) + 3/5*(d-c) + 4/5*(e-d) := by ring

theorem total_positions_window_increment_le (x : ℕ → ℝ) (hx : Monotone x) (m : ℕ) :
    (∑ i ∈ range m, (x (i+4) - (x i+x (i+1)+x (i+2)+x (i+3)+x (i+4))/5)) ≤
      2 * (x (m+3) - x 0) := by
  let g := fun i => x (i+1) - x i
  have hg : ∀ i, 0 ≤ g i := fun i => sub_nonneg.mpr (hx (by omega))
  have h := total_window_log_increment_le g hg m
  have ht : (∑ k ∈ range (m+3), g k) = x (m+3) - x 0 := by
    simpa only [zero_add] using consecutive_differences_telescope x 0 (m+3)
  rw [ht] at h
  convert h using 1
  apply sum_congr rfl
  intro i _
  rw [one_window_increment]
  dsimp [g]
  ring

theorem sum_log_le_of_average_le (f : ℕ → ℝ) (m : ℕ) {A : ℝ}
    (hA : 0 < A) (hf : ∀ i < m, 0 < f i)
    (h : (∑ i ∈ range m, f i) ≤ (m : ℝ) * A) :
    (∑ i ∈ range m, Real.log (f i)) ≤ (m : ℝ) * Real.log A := by
  have hb (i : ℕ) (hi : i ∈ range m) :
      Real.log (f i) ≤ Real.log A + f i / A - 1 := by
    have hpos := hf i (mem_range.mp hi)
    have hlog := Real.log_le_sub_one_of_pos (div_pos hpos hA)
    rw [Real.log_div hpos.ne' hA.ne'] at hlog
    linarith only [hlog]
  have hs := sum_le_sum hb
  simp only [sum_sub_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    div_eq_mul_inv, ← sum_mul] at hs
  have hdiv : (∑ i ∈ range m, f i) / A ≤ (m : ℝ) := (div_le_iff₀ hA).mpr h
  rw [div_eq_mul_inv] at hdiv
  linarith only [hs, hdiv]

theorem log_positions_at_lag_le (x : ℕ → ℝ) (hx : StrictMono x)
    {m j : ℕ} {U : ℝ} (hj0 : 0 < j) (hj : j ≤ 4) (hU : 0 < U)
    (hspan : x (m+3) - x 0 ≤ (m : ℝ)*U/4) :
    (∑ i ∈ range m, Real.log (x (i+j) - x i)) ≤
      (m : ℝ) * Real.log (j*U/4) := by
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  apply sum_log_le_of_average_le (fun i => x (i+j) - x i) m
  · exact div_pos (mul_pos hjR hU) (by norm_num)
  · intro i _
    exact sub_pos.mpr (hx (by omega))
  · have hh := total_positions_at_lag_le x hx.monotone (m := m) hj
    calc
      _ ≤ (j : ℝ) * (x (m+3) - x 0) := hh
      _ ≤ (j : ℝ) * ((m : ℝ)*U/4) := mul_le_mul_of_nonneg_left hspan hjR.le
      _ = _ := by ring

#print axioms StrongRudin.log_positions_at_lag_le
#print axioms StrongRudin.total_positions_at_lag_le
#print axioms StrongRudin.total_positions_window_increment_le
#print axioms StrongRudin.total_lag_distances_le
#print axioms StrongRudin.total_window_log_increment_le
end StrongRudin
