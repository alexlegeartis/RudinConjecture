import UnifiedWindow
import Archive90

namespace StrongRudin.UnifiedWindow

theorem stride86_simple_check : ∀ K : Fin 209, 22≤K.val →
    recIndex K.val<85*(K.val-20)+(K.val-1) := by decide +kernel

/-- Compared to spacing alone only the case of a 20-hit tail
at K=209 needs a stronger bound. A 23-position prior window
already suffices to prove that tail bound. -/
theorem window86_of_one_tail {K : Nat} {n : Nat → Nat}
    (lo : 22≤K) (hi : K≤209)
    (upper : n (K-1)≤n 0+recIndex K)
    (spacing : ∀ j<K, K≤j+20 → n j+(K-j-1) ≤ n (K-1))
    (longTail : K=209 → n 189+23≤n 208) :
    ∃ j, j+20<K ∧ ∀ i≤20, n (j+i)≤n j+86*i := by
  let L := fun h : Nat => if K=209 ∧ h=20 then 23 else h-1
  apply of_span_guard (L:=L) (by omega) upper
  · intro j jk late
    dsimp [L]
    split
    · rename_i ep
      have e : j=189 := by omega
      rw [e,ep.1]
      exact longTail ep.1
    · exact spacing j jk late
  · intro j jk late
    dsimp [L]
    split
    · rename_i ep
      have e : j=189 := by omega
      rw [e,ep.1]
      decide +kernel
    · rename_i ep
      by_cases hh : K=209
      · have e : recIndex K=16276 := by rw [hh]; decide +kernel
        rw [e]
        omega
      · have d := stride86_simple_check ⟨K,by omega⟩ lo
        change recIndex K<85*(K-20)+(K-1) at d
        omega

theorem eighty_six_implies_ninety (v : List Nat) :
    SortedSigns.fits 86 v=true → SortedSigns.fits 90 v=true := by
  intro h
  rw [SortedSigns.fits,List.all_eq_true] at h ⊢
  intro p hp
  have a := of_decide_eq_true (h p hp)
  exact decide_eq_true (Nat.le_trans a (Nat.mul_le_mul_right p.2 (by decide)))

theorem no_86_in_historical_archive {v : List Nat} (mem : v∈SortedSigns.archive) :
    SortedSigns.fits 86 v=false := by
  have c := List.all_eq_true.mp SortedSigns.archive90.2 v mem
  cases h : SortedSigns.fits 86 v
  · rfl
  · simp [eighty_six_implies_ninety v h] at c

#print axioms window86_of_one_tail
#print axioms no_86_in_historical_archive
end StrongRudin.UnifiedWindow

namespace StrongRudin.UnifiedWindow

def early840 : List Nat :=
  [0,3,11,13,26,37,46,57,68,85,114,120,154,179,198,220,241,272,322,332,387]

/-- Narrower geometry still cannot rule out actual square windows
without retaining the minimal-record hypothesis. -/
theorem true_86_window :
    early840.length=21 ∧ early840.Pairwise (· < ·) ∧
    SortedSigns.fits 86 early840=true ∧
    ∀ x∈early840, ∃ y : Nat, y*y=961+840*x := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  have hc : early840.all (fun t => (961+840*t).sqrt*(961+840*t).sqrt==961+840*t)=true :=
    by decide +kernel
  intro x hx
  exact ⟨(961+840*x).sqrt,beq_iff_eq.mp (List.all_eq_true.mp hc x hx)⟩

#print axioms true_86_window
end StrongRudin.UnifiedWindow
