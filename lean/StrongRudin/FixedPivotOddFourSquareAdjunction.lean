import StrongRudin.OddActualSquareIndex
import Mathlib.Tactic.Linarith
namespace StrongRudin.FixedPivot

/-- Adjoin an actual square radical to a chosen-place state. The
transition exposes precisely the ramification factor measured at the
old chosen prime. Prior physical radicals must be transported. -/
theorem fourSquareAdjunction {S : Type*}
    (Idx : S → ℕ) (present : S → Fin 4 → Prop) (a : Fin 4 → ℤ)
    (base : S) (hbase : Idx base=1)
    (step : ∀ (s : S) (i : Fin 4), ∃ t : S, present t i ∧
      (∀ j, present s j → present t j) ∧
      Idx t = Idx s * (if (2:ℤ) ∣ (Idx s:ℤ)*a i then 1 else 2)) :
    ∃ t : S, (∀ i, present t i) ∧
      Idx t = if ∃ i, ¬ (2:ℤ) ∣ a i then 2 else 1 := by
  classical
  have part (T : Finset (Fin 4)) : ∃ t : S, (∀ i ∈ T, present t i) ∧
      Idx t = if ∃ i ∈ T, ¬ (2:ℤ) ∣ a i then 2 else 1 := by
    induction T using Finset.induction_on with
    | empty =>
      exact ⟨base,by simp,by simpa using hbase⟩
    | @insert i T hnot ih =>
      obtain ⟨s,hold,hs⟩ := ih
      obtain ⟨t,hnew,hcarry,ht⟩ := step s i
      refine ⟨t,?_,?_⟩
      · intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact hnew
        · exact hcarry j (hold j hj)
      · by_cases h : ∃ j ∈ T, ¬ (2:ℤ) ∣ a j
        · have hj : ∃ j ∈ insert i T, ¬ (2:ℤ) ∣ a j := by
            obtain ⟨j,hj,hp⟩ := h
            exact ⟨j,Finset.mem_insert_of_mem hj,hp⟩
          rw [if_pos h] at hs
          rw [ht,hs,if_pos hj]
          norm_num
        · rw [if_neg h] at hs
          by_cases hi : (2:ℤ) ∣ a i
          · have hn : ¬ ∃ j ∈ insert i T, ¬ (2:ℤ) ∣ a j := by
              rintro ⟨j,hj,hp⟩
              rcases Finset.mem_insert.mp hj with rfl | hj
              · exact hp hi
              · exact h ⟨j,hj,hp⟩
            simpa only [hs,Nat.cast_one,one_mul,if_pos hi,if_neg hn] using ht
          · have hp : ∃ j ∈ insert i T, ¬ (2:ℤ) ∣ a j := ⟨i,Finset.mem_insert_self ..,hi⟩
            simpa only [hs,Nat.cast_one,one_mul,if_neg hi,if_pos hp] using ht
  obtain ⟨t,ht,he⟩ := part (Finset.univ : Finset (Fin 4))
  exact ⟨t,by simpa using ht,by simpa using he⟩

theorem fourSquareAdjunction_low_index (a : Fin 4 → ℕ)
    (low : (∑ i, a i) ≤ 1) :
    (if ∃ i, ¬ (2:ℤ) ∣ (a i:ℤ) then 2 else 1) = (∑ i, a i)+1 := by
  classical
  by_cases h : ∃ i, ¬ (2:ℤ) ∣ (a i:ℤ)
  · obtain ⟨i,hi⟩ := h
    have al := Finset.single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    have ai : a i=1 := by omega
    rw [if_pos ⟨i,hi⟩]
    omega
  · rw [if_neg h]
    have az (i : Fin 4) : a i=0 := by
      have al := Finset.single_le_sum (f:=a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      have he : (2:ℤ) ∣ (a i:ℤ) := by by_contra hn; exact h ⟨i,hn⟩
      omega
    simp [az]

#print axioms fourSquareAdjunction
#print axioms fourSquareAdjunction_low_index
end StrongRudin.FixedPivot
