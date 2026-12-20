import StrongRudin.WindowAveraging
import StrongRudin.NumericJensen
import Mathlib.Tactic.Positivity

namespace StrongRudin
open Finset
open scoped BigOperators

theorem offset_log_positions_le (x : ℕ → ℝ) (hx : StrictMono x)
    {m j r : ℕ} {U : ℝ} (hj0 : 0 < j) (hjr : r+j ≤ 4) (hU : 0 < U)
    (hspan : x (m+3) - x 0 ≤ (m : ℝ)*U/4) :
    (∑ i ∈ range m, Real.log (x (i+r+j) - x (i+r))) ≤
      (m : ℝ) * Real.log (j*U/4) := by
  have hjR : (0 : ℝ) < j := by exact_mod_cast hj0
  apply sum_log_le_of_average_le (fun i => x (i+r+j) - x (i+r)) m
  · exact div_pos (mul_pos hjR hU) (by norm_num)
  · intro i _
    exact sub_pos.mpr (hx (by omega))
  · let g := fun i => x (i+1) - x i
    have hg : ∀ i, 0 ≤ g i := fun i => sub_nonneg.mpr (hx.monotone (by omega))
    have ht (i l : ℕ) : (∑ k ∈ range l, g (i+k)) = x (i+l) - x i :=
      consecutive_differences_telescope x i l
    calc
      (∑ i ∈ range m, (x (i+r+j) - x (i+r))) =
          ∑ i ∈ range m, ∑ k ∈ range j, g (i+(r+k)) := by
        simp only [← Nat.add_assoc, ht]
      _ = ∑ k ∈ range j, ∑ i ∈ range m, g (i+(r+k)) := sum_comm
      _ ≤ ∑ _k ∈ range j, ∑ i ∈ range (m+3), g i := by
        apply sum_le_sum
        intro k hk
        have hk' := mem_range.mp hk
        exact shift_sum_le_total g hg (by omega : r+k ≤ 3)
      _ = (j : ℝ) * (x (m+3) - x 0) := by
        have he := ht 0 (m+3)
        simp only [zero_add] at he
        rw [he]
        simp [mul_sub]
      _ ≤ (j : ℝ) * ((m : ℝ)*U/4) := mul_le_mul_of_nonneg_left hspan hjR.le
      _ = _ := by ring

private noncomputable def lagLog (x : ℕ → ℝ) (s r j : ℕ) : ℝ := Real.log (x (s+r+j) - x (s+r))

noncomputable def windowLogV (x : ℕ → ℝ) (s : ℕ) : ℝ :=
  lagLog x s 0 1 + lagLog x s 1 1 + lagLog x s 2 1 + lagLog x s 3 1 +
    lagLog x s 0 2 + lagLog x s 1 2 + lagLog x s 2 2 +
    lagLog x s 0 3 + lagLog x s 1 3 + lagLog x s 0 4

theorem sum_windowLogV_upper (x : ℕ → ℝ) (hx : StrictMono x)
    {m : ℕ} {U : ℝ} (hU : 0 < U)
    (hspan : x (m+3) - x 0 ≤ (m : ℝ)*U/4) :
    (∑ s ∈ range m, windowLogV x s) ≤ (m : ℝ) * (10*Real.log U - 8.19) := by
  have aux (r j : ℕ) (h0 : 0 < j) (hj : r+j ≤ 4) :
      (∑ s ∈ range m, lagLog x s r j) ≤ m * Real.log (j*U/4) :=
    offset_log_positions_le x hx h0 hj hU hspan
  have h01 := aux 0 1 (by decide) (by decide)
  have h11 := aux 1 1 (by decide) (by decide)
  have h21 := aux 2 1 (by decide) (by decide)
  have h31 := aux 3 1 (by decide) (by decide)
  have h02 := aux 0 2 (by decide) (by decide)
  have h12 := aux 1 2 (by decide) (by decide)
  have h22 := aux 2 2 (by decide) (by decide)
  have h03 := aux 0 3 (by decide) (by decide)
  have h13 := aux 1 3 (by decide) (by decide)
  have h04 := aux 0 4 (by decide) (by decide)
  simp only [Nat.cast_one, Nat.cast_ofNat, one_mul] at h01 h11 h21 h31 h02 h12 h22 h03 h13 h04
  have hr (c : ℝ) (hc : 0 < c) :
      Real.log (c*U/4) = Real.log U - Real.log (4/c) := by
    rw [Real.log_div (mul_pos hc hU).ne' (by norm_num), Real.log_mul hc.ne' hU.ne',
      Real.log_div (by norm_num) hc.ne']
    ring
  have hr1 := hr 1 (by norm_num)
  simp only [one_mul, div_one] at hr1
  rw [hr1] at h01 h11 h21 h31
  rw [hr 2 (by norm_num)] at h02 h12 h22
  rw [hr 3 (by norm_num)] at h03 h13
  rw [hr 4 (by norm_num)] at h04
  have hn : 0 ≤ (m : ℝ) := by positivity
  have hc := mul_le_mul_of_nonneg_left Numeric.jensen_log_gt_819.le hn
  rw [← Numeric.jensen_log_four_terms] at hc
  simp only [windowLogV, sum_add_distrib]
  linarith only [h01,h11,h21,h31,h02,h12,h22,h03,h13,h04,hc]

#print axioms StrongRudin.sum_windowLogV_upper

private theorem positive_log_prod_list (l : List ℝ) (h : ∀ z ∈ l, 0 < z) :
    0 < l.prod ∧ Real.log l.prod = (l.map Real.log).sum := by
  induction l with
  | nil => simp
  | cons f fs ih =>
    have hf := h f (List.mem_cons_self)
    have ht : ∀ z ∈ fs, 0 < z := fun z hz => h z (List.mem_cons_of_mem _ hz)
    obtain ⟨hp,hl⟩ := ih ht
    simp only [List.prod_cons, List.map_cons, List.sum_cons, Real.log_mul hf.ne' hp.ne', hl]
    exact ⟨mul_pos hf hp, trivial⟩

def windowV (x : ℕ → ℝ) (s : ℕ) : List ℝ :=
  let d := fun r j => x (s+r+j) - x (s+r)
  [d 0 1,d 1 1,d 2 1,d 3 1,d 0 2,d 1 2,d 2 2,d 0 3,d 1 3,d 0 4]

theorem log_windowV (x : ℕ → ℝ) (hx : StrictMono x) (s : ℕ) :
    Real.log (windowV x s).prod = windowLogV x s := by
  have hp (r j : ℕ) (hj : 0 < j) : 0 < (x (s+r+j) - x (s+r)) := sub_pos.mpr (hx (by omega))
  have hl : ∀ z ∈ windowV x s, 0 < z := by
    intro z hz
    simp only [windowV, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with h|h|h|h|h|h|h|h|h|h <;> rw [h] <;> apply hp <;> decide
  rw [(positive_log_prod_list _ hl).2]
  simp only [windowV, windowLogV, lagLog, List.map_cons, List.map_nil, List.sum_cons,
    List.sum_nil]
  ring

theorem averaged_window_bound (n : ℕ → ℝ) (hn : StrictMono n)
    (ell : ℕ → ℝ) (hell : Monotone ell)
    {m : ℕ} (hm : 0 < m) {W U T : ℝ} (hU : 0 < U)
    (hspan : n (m+3) - n 0 ≤ (m : ℝ)*U/4)
    (hratio : 2 * (ell (m+3) - ell 0) ≤ T)
    (hlocal : ∀ i < m,
       0.021 * (W/2) ≤ 0.38 * Real.log (windowV n i).prod +
         0.5 * Real.log (n (i+4)-n i) +
         (ell (i+4) - (ell i+ell (i+1)+ell (i+2)+ell (i+3)+ell (i+4))/5) + 4.88) :
    0.021 * (W/2) ≤ 4.3 * Real.log U + 1.77 + T/(m : ℝ) := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hV := sum_windowLogV_upper n hn hU hspan
  simp only [← log_windowV n hn] at hV
  have hL := offset_log_positions_le n hn (m:=m) (r:=0) (j:=4) (by decide) (by decide) hU hspan
  simp only [Nat.cast_ofNat, add_zero,
    show (4:ℝ)*U/4 = U by ring] at hL
  have hI := (total_positions_window_increment_le ell hell m).trans hratio
  have hs := Finset.sum_le_sum (s:=range m) (fun i hi => hlocal i (mem_range.mp hi))
  simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum] at hs
  have hh : (m : ℝ) * (0.021 * (W/2)) ≤ (m : ℝ) * (4.3 * Real.log U + 1.77) + T := by
    linarith only [hV,hL,hI,hs,hmR]
  have hT : T/(m : ℝ)*(m : ℝ) = T := div_mul_cancel₀ _ hmR.ne'
  apply (mul_le_mul_iff_right₀ hmR).mp
  linarith only [hh,hT]
#print axioms StrongRudin.averaged_window_bound
end StrongRudin
