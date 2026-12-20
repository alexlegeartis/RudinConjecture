import StrongRudin.Checker
import Mathlib.Data.Nat.GCD.Basic

/-! A reference verifier for increasing lists with forbidden quartets.
A successful run returns true. A missing arithmetic certificate always
leaves the quartet available. -/
namespace StrongRudin.Search

theorem affine (keep : Shape → Bool) (x r b c d : ℕ) (hr : 0 < r) :
    lookup keep x (x+r*b) (x+r*c) (x+r*d) = keep (key b c d) := by
  simp only [lookup,Nat.add_sub_cancel_left,key,Nat.gcd_mul_left,
    ← Nat.mul_add, ← Nat.mul_sub, Nat.mul_div_mul_left _ _ hr]
  have h : r * (b+c) ≤ r*d ↔ b+c ≤ d :=
    ⟨fun he => Nat.le_of_mul_le_mul_left he hr, Nat.mul_le_mul_left _⟩
  simp only [h]

private theorem flip_dvd (b c d : ℕ) :
    Nat.gcd b (Nat.gcd c d) ∣ Nat.gcd (d-c) (Nat.gcd (d-b) d) := by
  have hb := Nat.gcd_dvd_left b (Nat.gcd c d)
  have h := Nat.gcd_dvd_right b (Nat.gcd c d)
  have hc := h.trans (Nat.gcd_dvd_left _ _)
  have hd := h.trans (Nat.gcd_dvd_right _ _)
  exact Nat.dvd_gcd (Nat.dvd_sub hd hc) (Nat.dvd_gcd (Nat.dvd_sub hd hb) hd)

theorem reflection {b c d : ℕ} (hb : b ≤ d) (hc : c ≤ d) :
    key (d-c) (d-b) d = key b c d := by
  have rev := flip_dvd (d-c) (d-b) d
  rw [Nat.sub_sub_self hb, Nat.sub_sub_self hc] at rev
  have g := Nat.dvd_antisymm rev (flip_dvd b c d)
  simp only [key,g,Nat.sub_sub_self hb,Nat.sub_sub_self hc]
  split <;> split <;> first | rfl | simp only [show d-c=b by omega, show d-b=c by omega]

/-- Soundness needs only that clearing bit j preserves every different bit. -/
theorem bits_ok {f : Nat → Bool} {n v a : Nat} (live : v.testBit a = true)
    (pass : bits f n v = true) : f a = true := by
  induction n generalizing v with
  | zero =>
    have hv : v = 0 := by simpa [bits] using pass
    simp [hv] at live
  | succ n ih =>
    have hv : v ≠ 0 := by intro h; simp [h] at live
    simp only [bits, beq_iff_eq, hv, ↓reduceIte, Bool.and_eq_true] at pass
    by_cases h : v.log2 = a
    · exact h ▸ pass.1
    · exact ih (v := v ^^^ (2^v.log2)) (by simp [live, h]) pass.2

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
  | zero => simp [choices, live h le_rfl (by omega), Nat.lt_succ_of_le (bd h (by omega))]
  | succ r ih =>
    have bit := ih (h := h+1) (fun i j lt hj => inc i j lt (by omega))
      (fun i hi => bd i (by omega)) (fun i lo hi => live i (by omega) (by omega))
    have nz : choices s (h+1) r v ≠ 0 := by intro e; simp [e] at bit
    have le := (Nat.le_log2 nz).mpr (Nat.ge_two_pow_of_testBit bit)
    have lt := Nat.lt_of_lt_of_le (inc h (h+1) (by omega) (by omega)) le
    simp [choices, live h le_rfl (by omega)]
    have := bd h (by omega)
    omega

/-- The bit for every unused hit survives at every depth. -/
theorem complete {row : Rows} {x : Nat → Nat} {s last : Nat}
    (inc : ∀ i j, i < j → j ≤ last → x i < x j)
    (bd : ∀ i ≤ last, x i ≤ s*i)
    (safe : ∀ i j k l, i < j → j < k → k < l → l ≤ last →
      ok row (x i) (x j) (x k) (x l) = true)
    (r : Nat) (p : List Nat) (v : Nat) (len : p.length + r = last+1)
    (ord : p.Pairwise (· > ·)) (used : ∀ a ∈ p, ∃ i < p.length, x i = a)
    (live : ∀ i, p.length ≤ i → i ≤ last → v.testBit (x i) = true) :
    walk row s r p v = false := by
  induction r generalizing p v with
  | zero => rfl
  | succ r ih =>
    have le : p.length ≤ last := by omega
    have here := live _ (Nat.le_refl _) le
    have hv : v ≠ 0 := by intro h; simp [h] at here
    apply Bool.eq_false_iff.mpr
    intro pass
    rw [walk, if_neg (by simpa using hv : ¬ (v == 0) = true)] at pass
    have choice : (choices s p.length r v).testBit (x p.length) = true := by
      apply choices_ok (x := x)
      · exact fun i j lt hj => inc i j lt (by omega)
      · exact fun i hi => bd i (by omega)
      · exact fun i lo hi => live i lo (by omega)
    have next := bits_ok choice pass
    have hlt (u) (hu : u ∈ p) : x p.length > u := by
      obtain ⟨i,hi,rfl⟩ := used u hu
      exact inc _ _ hi le
    apply Bool.eq_false_iff.mp _ next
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

theorem check_sound {row : Rows} {x : Nat → Nat} {s last : Nat}
    (zero : x 0 = 0) (inc : ∀ i j, i < j → j ≤ last → x i < x j)
    (bd : ∀ i ≤ last, x i ≤ s*i)
    (safe : ∀ i j k l, i < j → j < k → k < l → l ≤ last →
      ok row (x i) (x j) (x k) (x l) = true) (pass : check row s last = true) :
    False := by
  have bad : check row s last = false := by
    apply complete inc bd safe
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
      simp only [decide_eq_true lt, Bool.true_and, Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr (fun hx => (show x i ≠ 0 by omega) (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hx))
  simp [pass] at bad

end StrongRudin.Search
