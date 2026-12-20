import StrongRudin.ProjectionRank

/-! An elementary construction of the orthogonal projection needed in
the rank argument. We adjoin one vector at a time. -/
namespace StrongRudin
open Finset

variable {K : ℕ}

/-- A symmetric projection fixing any prescribed finite family of vectors,
with trace bounded by the number of generators. -/
theorem projection_for_family {ι : Type} (v : ι → Fin K → ℝ) (S : Finset ι) :
    ∃ (r : ℕ) (P : Fin K → Fin K → ℝ), r ≤ S.card ∧
      (∀ i j, P i j = P j i) ∧
      (∀ i j, (∑ l, P i l * P l j) = P i j) ∧
      (∑ i, P i i) = (r:ℝ) ∧
      ∀ a ∈ S, ∀ i, (∑ j, P i j * v a j) = v a i := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, fun _ _ => 0, by simp⟩
  | @insert a S ha ih =>
    obtain ⟨r,P,hr,sym,idem,tr,fix⟩ := ih
    rw [card_insert_of_notMem ha]
    by_cases fa : ∀ i, (∑ j, P i j * v a j) = v a i
    · refine ⟨r,P,by omega,sym,idem,tr,?_⟩
      intro b hb
      rcases mem_insert.mp hb with rfl|h
      · exact fa
      · exact fix b h
    let u := fun i => v a i - ∑ j, P i j * v a j
    let t := ∑ i, u i ^ 2
    have tn : t ≠ 0 := by
      push Not at fa
      obtain ⟨i,h⟩ := fa
      have ui : u i ≠ 0 := sub_ne_zero.mpr (Ne.symm h)
      exact ne_of_gt (sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ _,sq_pos_of_ne_zero ui⟩)
    have ortho (i : Fin K) : (∑ l, P i l * u l) = 0 := by
      simp only [u, mul_sub, sum_sub_distrib, mul_sum, ← mul_assoc]
      rw [sum_comm (f := fun l j => P i l * P l j * v a j)]
      simp only [← sum_mul, idem, sub_self]
    have trans (j : Fin K) : (∑ l, u l * P l j) = 0 := by
      simpa only [fun l => sym j l, mul_comm (u _)] using ortho j
    have perp (x : Fin K → ℝ) : (∑ i, u i * (∑ j, P i j * x j)) = 0 := by
      simp only [mul_sum, ← mul_assoc]
      rw [sum_comm]
      simp only [← sum_mul, trans, zero_mul, sum_const_zero]
    have dot : (∑ i, u i * v a i) = t := by
      calc
        _ = ∑ i, (u i ^ 2 + u i * (∑ j, P i j * v a j)) := by
          exact sum_congr rfl fun i _ => by dsimp [u]; ring
        _ = t := by rw [sum_add_distrib, perp, add_zero]
    let Q := fun i j => P i j + u i * u j / t
    refine ⟨r+1,Q,by omega,?_,?_,?_,?_⟩
    · intro i j
      dsimp [Q]
      rw [sym i j,mul_comm (u i)]
    · intro i j
      calc
        _ = ∑ l, (P i l * P l j + (u i/t)*(u l * P l j) +
            (u j/t)*(P i l * u l) + (u i*u j/t^2)*(u l^2)) := by
          exact sum_congr rfl fun l _ => by dsimp [Q]; ring
        _ = Q i j := by
          rw [sum_add_distrib, sum_add_distrib, sum_add_distrib, idem,
            ← mul_sum, trans, ← mul_sum, ortho, ← mul_sum]
          change P i j + _ * 0 + _ * 0 + _ * t = P i j + u i * u j / t
          simp only [mul_zero, add_zero]
          field_simp
    · simp only [Q, sum_add_distrib, tr, div_eq_mul_inv, ← sum_mul, ← sq, Nat.cast_add, Nat.cast_one]
      exact congrArg ((r:ℝ) + ·) (mul_inv_cancel₀ tn)
    · intro b hb i
      have row : (∑ j, Q i j * v b j) =
          (∑ j, P i j * v b j) + u i/t * (∑ j, u j * v b j) := by
        rw [mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j _ => by dsimp [Q]; ring
      rw [row]
      rcases mem_insert.mp hb with rfl|h
      · rw [dot, div_mul_cancel₀ _ tn]
        dsimp [u]
        ring
      · have h0 := perp (v b)
        simp only [fix b h] at h0
        rw [fix b h, h0, mul_zero, add_zero]

/-- Every generating family for the columns of the centered and rescaled
matrix has at least K-3 members. -/
theorem rank_from_spanning {ι : Type} [Fintype ι] {s : ℕ} {μ D : ℝ}
    (hk : 249 ≤ K) (hks : K ≤ 8*s)
    (hD : D = 2*Real.log K - (2*Real.log 2 - Real.log 3))
    (hm : (s:ℝ)*Real.log s ≤ K*μ)
    (F : Fin K → Fin K → ℝ)
    (diag : ∀ i, F i i = μ)
    (off : ∀ i j, i ≠ j → |F i j| ≤ D/K)
    (v : ι → Fin K → ℝ)
    (span : ∀ j, ∃ c : ι → ℝ, ∀ i, F i j = ∑ a, c a * v a i)
    (size : Fintype.card ι ≤ s+1) :
    K ≤ Fintype.card ι + 3 := by
  obtain ⟨r,P,hr,sym,idem,tr,fix⟩ := projection_for_family v univ
  rw [card_univ] at hr
  have fixes (i j : Fin K) : (∑ l, P i l * F l j) = F i j := by
    obtain ⟨c,hc⟩ := span j
    simp only [hc, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro a ha
    rw [← fix a ha i, mul_sum]
    exact sum_congr rfl fun l _ => by ring
  have := rank_from_projection hk hks (hr.trans size) hD hm F P diag off sym idem fixes tr
  omega

end StrongRudin
