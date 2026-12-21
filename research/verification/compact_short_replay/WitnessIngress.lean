import TaggedReplay

namespace StrongRudin.Search.Compact.WitnessIngress

private theorem restrict_ok {f : Nat → Nat} {p : List Nat} {v d : Nat}
    (live : v.testBit d = true)
    (safe : ∀ i ∈ p, (f i).testBit d = true) :
    (restrict f p v).testBit d = true := by
  induction p generalizing v with
  | nil => exact live
  | cons i p ih =>
    exact ih (by simp [live, safe i (by simp)]) (fun j hj => safe j (by simp [hj]))

def ok (row : Rows) (i j a d : Nat) : Bool :=
  (row (j-i) (a-i)).testBit (d-i)

private theorem refine_ok {row : Rows} {p : List Nat} {v a d : Nat}
    (ord : p.Pairwise (· > ·)) (live : v.testBit d = true)
    (safe : ∀ i ∈ p, ∀ j ∈ p, i < j → i ≤ d ∧ ok row i j a d = true) :
    (refineTail row a p v).testBit d = true := by
  induction p generalizing v with
  | nil => exact live
  | cons j p ih =>
    obtain ⟨lt,rest⟩ := List.pairwise_cons.mp ord
    rw [refineTail]
    apply ih rest
    · apply restrict_ok live
      intro i hi
      have h := safe i (by simp [hi]) j (by simp) (lt i hi)
      rw [Nat.testBit_shiftLeft]
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true h.1, h.2⟩
    · exact fun i hi k hk => safe i (by simp [hi]) k (by simp [hk])

/-- Reserving the latest possible tail never removes a feasible first hit. -/
theorem choices_ok {x : Nat → Nat} {s h r v : Nat}
    (inc : ∀ i j, i < j → j ≤ h+r → x i < x j)
    (bd : ∀ i ≤ h+r, x i ≤ s*i)
    (live : ∀ i, h ≤ i → i ≤ h+r → v.testBit (x i) = true) :
    (choices s h r v).testBit (x h) = true := by
  induction r generalizing h with
  | zero => simp [choices, live h (Nat.le_refl _) (by omega), Nat.lt_succ_of_le (bd h (by omega))]
  | succ r ih =>
    have bit := ih (h := h+1) (fun i j lt hj => inc i j lt (by omega))
      (fun i hi => bd i (by omega)) (fun i lo hi => live i (by omega) (by omega))
    have nz : choices s (h+1) r v ≠ 0 := by intro e; simp [e] at bit
    have le := (Nat.le_log2 nz).mpr (Nat.ge_two_pow_of_testBit bit)
    have lt := Nat.lt_of_lt_of_le (inc h (h+1) (by omega) (by omega)) le
    simp [choices, live h (Nat.le_refl _) (by omega)]
    have := bd h (by omega)
    omega

/-- The bit for every unused hit survives at every depth. -/
theorem witness_complete {row : Rows} {x : Nat → Nat} {s last : Nat}
    (inc : ∀ i j, i < j → j ≤ last → x i < x j)
    (bd : ∀ i ≤ last, x i ≤ s*i)
    (safe : ∀ i j k l, i < j → j < k → k < l → l ≤ last →
      ok row (x i) (x j) (x k) (x l) = true)
    (r : Nat) (p : List Nat) (v : Nat) (len : p.length + r = last+1)
    (ord : p.Pairwise (· > ·)) (used : ∀ a ∈ p, ∃ i < p.length, x i = a)
    (live : ∀ i, p.length ≤ i → i ≤ last → v.testBit (x i) = true) :
    WitnessPath row s r p v ((List.range' p.length r).map x) := by
  induction r generalizing p v with
  | zero => exact .done _ _
  | succ r ih =>
    have le : p.length ≤ last := by omega
    have here := live _ (Nat.le_refl _) le
    have choice : (choices s p.length r v).testBit (x p.length) = true := by
      apply choices_ok (x := x)
      · exact fun i j lt hj => inc i j lt (by omega)
      · exact fun i hi => bd i (by omega)
      · exact fun i lo hi => live i lo (by omega)
    have hlt (u) (hu : u ∈ p) : x p.length > u := by
      obtain ⟨i,hi,rfl⟩ := used u hu
      exact inc _ _ hi le
    rw [List.range'_succ, List.map_cons]
    apply WitnessPath.step _ choice
    change WitnessPath row s r (x p.length::p) _ ((List.range' (x p.length::p).length r).map x)
    apply ih
    · simp only [List.length_cons]; omega
    · exact List.pairwise_cons.mpr ⟨hlt,ord⟩
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact ⟨p.length, Nat.lt_succ_self _, rfl⟩
      · obtain ⟨i,hi,ei⟩ := used a ha
        exact ⟨i,Nat.lt_succ_of_lt hi,ei⟩
    · intro l hl hu
      have lt : p.length < l := hl
      have gt := inc _ _ lt hu
      apply refine_ok ord
      · simp [live l (Nat.le_of_lt lt) hu, Nat.not_lt.mpr gt]
      · intro a ha b hb ab
        obtain ⟨i,hi,rfl⟩ := used a ha
        obtain ⟨j,hj,rfl⟩ := used b hb
        have ij : i < j := by
          rcases Nat.lt_trichotomy i j with h|h|h
          · exact h
          · simp [h] at ab
          · exact False.elim (Nat.lt_asymm ab (inc j i h (by omega)))
        exact ⟨Nat.le_of_lt (inc i l (by omega) hu), safe _ _ _ _ ij hj lt hu⟩


#print axioms witness_complete
end StrongRudin.Search.Compact.WitnessIngress
