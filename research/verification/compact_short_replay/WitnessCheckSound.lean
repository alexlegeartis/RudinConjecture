import WitnessIngress
import TagPhysics

namespace StrongRudin.Search.Compact.WitnessIngress

def certifiedCheck (row : Rows) (s last : Nat) : Bool :=
  taggedWalk currentCuts row s last [0] (2^(s*last+1)-2)

theorem certifiedCheck_sound {row : Rows} {x : Nat → Nat} {s last A q : Nat}
    (zero : x 0 = 0) (inc : ∀ i j, i < j → j ≤ last → x i < x j)
    (bd : ∀ i ≤ last, x i ≤ s*i)
    (safe : ∀ i j k l, i < j → j < k → k < l → l ≤ last →
      ok row (x i) (x j) (x k) (x l) = true)
    (q0 : 0<q) (cap : q≤2^4000)
    (hits : ∀ i≤last, ∃ z : Nat, z*z=A+q*x i)
    (pass : certifiedCheck row s last=true) : False := by
  let xs := (List.range' 1 last).map x
  have path : WitnessPath row s last [0] (2^(s*last+1)-2) xs := by
    apply witness_complete inc bd safe
    · simp [Nat.add_comm]
    · simp
    · intro a ha
      simp only [List.mem_singleton] at ha
      exact ⟨0, by decide, zero.trans ha.symm⟩
    · intro i lo hi
      have pos := inc 0 i lo hi
      have lt := Nat.lt_succ_of_le (Nat.le_trans (bd i hi) (Nat.mul_le_mul_left s hi))
      have h : 1 < 2^(s*last+1) := by
        rw [Nat.pow_succ]
        have := Nat.two_pow_pos (s*last)
        omega
      rw [Nat.testBit_two_pow_sub_succ h]
      simp only [decide_eq_true lt,Bool.true_and,Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr (fun hx => (show x i ≠ 0 by omega) (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hx))
  have sq (j : Nat) (h : j ∈ [0]++xs) : ∃ z : Nat, z*z=A+q*j := by
    rcases List.mem_append.mp h with h|h
    · have eq := List.mem_singleton.mp h
      subst j
      simpa only [zero] using hits 0 (by omega)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      obtain ⟨t,ht,heq⟩ := List.mem_range'.mp hi
      exact hits i (by omega)
  have bad := no_certified_replay_with_actual_witness path q0 cap sq
  unfold certifiedCheck at pass
  exact Bool.noConfusion (pass.symm.trans bad)

#print axioms certifiedCheck_sound
end StrongRudin.Search.Compact.WitnessIngress
