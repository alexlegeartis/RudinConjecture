import UnifiedWindow

namespace StrongRudin.RationalRecordWindow
open UnifiedWindow

private theorem firstPeak (f : Nat → Int) (n : Nat) :
    ∃ j, j≤n ∧ (∀ i≤n, f i≤f j) ∧ ∀ i<j, f i<f j := by
  induction n with
  | zero => exact ⟨0, by omega, fun i h => by rw [show i=0 by omega]; exact Int.le_refl _,
      fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨j, jb, jmax, fst⟩ := ih
    by_cases h : f (n+1)≤f j
    · refine ⟨j, by omega, ?_, fst⟩
      intro i hi
      by_cases e : i=n+1
      · simpa [e] using h
      · exact jmax i (by omega)
    · refine ⟨n+1, by omega, ?_, ?_⟩
      · intro i hi
        by_cases e : i=n+1
        · simp [e]
        · have hj := jmax i (by omega)
          omega
      · intro i hi
        have hj := jmax i (by omega)
        omega

theorem rational_of_span_guard {n : Nat → Nat} {K a d r : Nat}
    (hr : r < K)
    (upper : n (K-1) ≤ n 0 + recIndex K)
    (tail : ∀ j < K, K ≤ j+r → n j + recordTail (K-j) ≤ n (K-1))
    (late : ∀ j < K, K ≤ j+r → d * recIndex K ≤ a*j + d*recordTail (K-j)) :
    ∃ j, j+r<K ∧ ∀ i≤r, d*n (j+i) ≤ d*n j+a*i := by
  let f := fun i : Nat => (d*n i:Int)-(a*i:Nat)
  obtain ⟨j, jb, jmax, fst⟩ := firstPeak f (K-1)
  have room : j+r<K := by
    by_cases bad : j+r<K
    · exact bad
    · exfalso
      have jp : 0<j := by omega
      have strict := fst 0 jp
      have up := Nat.mul_le_mul_left d upper
      have low := Nat.mul_le_mul_left d (tail j (by omega) (by omega))
      have guard := late j (by omega) (by omega)
      simp only [f, Int.natCast_zero, Int.natCast_mul] at strict
      simp only [Nat.mul_add] at up low
      have ns : d*n 0 + a*j < d*n j := by
        apply Int.ofNat_lt.mp
        simp only [Int.natCast_add, Int.natCast_mul]
        omega
      omega
  refine ⟨j, room, ?_⟩
  intro i hi
  have h := jmax (j+i) (by omega)
  simp only [f, Int.natCast_add, Int.natCast_mul, Int.mul_add] at h
  apply Int.ofNat_le.mp
  simp only [Int.natCast_add, Int.natCast_mul]
  omega

theorem small_finite : ∀ K : Fin 22, 9≤K.val →
    ∀ j : Fin 22, j.val<K.val → K.val≤j.val+8 →
      4*recIndex K.val < 41*j.val+4*recordTail (K.val-j.val)+1 := by decide +kernel

theorem large_finite : ∀ K : Fin 210, 22≤K.val →
    ∀ j : Fin 210, j.val<K.val → K.val≤j.val+20 →
      63*recIndex K.val < 5377*j.val+63*recordTail (K.val-j.val)+1 := by decide +kernel

theorem small_last_offset_cap : 41*8/4 = 82 := by decide
theorem large_last_offset_cap : 5377*20/63 = 1706 := by decide

theorem small_of_prior_span {n : Nat → Nat} {K : Nat} (lo : 9≤K) (hi : K≤21)
    (up : n (K-1) ≤ n 0 + recIndex K)
    (tail : ∀ j<K, K≤j+8 → n j+recordTail (K-j)≤n (K-1)) :
    ∃ j, j+8<K ∧ ∀ i≤8, 4*n (j+i) ≤ 4*n j+41*i := by
  apply rational_of_span_guard (by omega) up tail
  intro j hj hl
  have v := small_finite ⟨K,by omega⟩ lo ⟨j,by omega⟩ hj hl
  exact Nat.lt_succ_iff.mp v

theorem large_of_prior_span {n : Nat → Nat} {K : Nat} (lo : 22≤K) (hi : K≤209)
    (up : n (K-1) ≤ n 0 + recIndex K)
    (tail : ∀ j<K, K≤j+20 → n j+recordTail (K-j)≤n (K-1)) :
    ∃ j, j+20<K ∧ ∀ i≤20, 63*n (j+i) ≤ 63*n j+5377*i := by
  apply rational_of_span_guard (by omega) up tail
  intro j hj hl
  have v := large_finite ⟨K,by omega⟩ lo ⟨j,by omega⟩ hj hl
  exact Nat.lt_succ_iff.mp v

#print axioms rational_of_span_guard
#print axioms small_finite
#print axioms large_finite
#print axioms small_of_prior_span
#print axioms large_of_prior_span
end StrongRudin.RationalRecordWindow
