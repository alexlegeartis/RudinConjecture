import StrongRudin.Reduction

/-! A kernel-checked split of the reference verifier by first positive
offset. Branch certificates may check every offset in the first stride.
The optional live-mask interface skips only provably infeasible offsets. -/
namespace StrongRudin.Search

/-- The initial suffix contains the positive offsets through the global cap. -/
def firstOffsetMask (stride last : ℕ) : ℕ :=
  2^(stride*last+1)-2

/-- The mask left after the first selected positive offset. -/
def firstOffsetSuffix (stride last i : ℕ) : ℕ :=
  2^(stride*last+1)-2^(i+1)

/-- The reference walk after the fixed first offset, with exactly two
selected offsets and hence no quartet refinement yet. -/
def firstOffsetBranch (row : Rows) (stride last i : ℕ) : Bool :=
  walk row stride (last-1) [i,0] (firstOffsetSuffix stride last i)

private theorem firstOffsetMask_bit (s last j : ℕ) :
    (firstOffsetMask s last).testBit j = (decide (j < s*last+1) && decide (0 < j)) := by
  unfold firstOffsetMask
  rw [Nat.testBit_two_pow_sub_succ (x := 1) (Nat.one_lt_two_pow' _)]
  cases j with
  | zero => simp
  | succ j =>
    have hbit : (1 : ℕ).testBit (j+1) = false := Bool.eq_false_iff.mpr
      (fun ht => by have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht; omega)
    simp [hbit]

theorem firstOffsetSuffix_bit {s last i : ℕ} (hi : i ≤ s*last) (j : ℕ) :
    (firstOffsetSuffix s last i).testBit j =
      (decide (j < s*last+1) && decide (i < j)) := by
  have hp : 2^(i+1) ≤ 2^(s*last+1) := Nat.pow_le_pow_of_le (by decide) (by omega)
  have hpos := Nat.two_pow_pos (i+1)
  have hsub : 2^(i+1) = (2^(i+1)-1)+1 := by omega
  unfold firstOffsetSuffix
  conv_lhs => rw [hsub]
  rw [Nat.testBit_two_pow_sub_succ (by omega), Nat.testBit_two_pow_sub_one]
  by_cases hj : j < i+1
  · simp [hj, show ¬i < j by omega]
  · simp [hj, show i < j by omega]

/-- Enumerating the highest set bit first takes at most the number of bit
positions in the mask, with no hypothesis on how many are actually live. -/
theorem bits_complete_of_lt (f : ℕ → Bool) {fuel v : ℕ}
    (size : v < 2^fuel) (pass : ∀ j, v.testBit j = true → f j = true) :
    bits f fuel v = true := by
  induction fuel generalizing v with
  | zero =>
    have hv : v = 0 := by simp at size; omega
    simp [bits, hv]
  | succ fuel ih =>
    by_cases hv : v = 0
    · simp [bits, hv]
    have lv := (Nat.log2_eq_iff hv).mp rfl
    have logle : v.log2 ≤ fuel := by
      by_contra hn
      have hp : 2^(fuel+1) ≤ 2^v.log2 := Nat.pow_le_pow_of_le (by decide) (by omega)
      exact (not_le_of_gt size) (hp.trans lv.1)
    have hclear : v ^^^ (2^v.log2) < 2^fuel := by
      apply Nat.lt_pow_two_of_testBit
      intro j hj
      by_cases he : v.log2 = j
      · subst j
        simp [Nat.testBit_log2 hv]
      · have hp : 2^(v.log2+1) ≤ 2^j := Nat.pow_le_pow_of_le (by decide) (by omega)
        have hz := Nat.testBit_lt_two_pow (lv.2.trans_le hp)
        simp [hz, he]
    rw [bits, if_neg (by simpa only [beq_iff_eq] using hv)]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨pass _ (Nat.testBit_log2 hv), ih hclear ?_⟩
    intro j hj
    by_cases he : v.log2 = j
    · subst j
      simp [Nat.testBit_log2 hv] at hj
    · exact pass j (by simpa [he] using hj)

private theorem choices_live {s h r v i : ℕ}
    (hi : (choices s h r v).testBit i = true) :
    v.testBit i = true ∧ i ≤ s*h := by
  cases r with
  | zero =>
    simp only [choices, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq] at hi
    exact ⟨hi.1, Nat.le_of_lt_succ hi.2⟩
  | succ r =>
    simp only [choices, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq] at hi
    exact ⟨hi.1, Nat.le_of_lt_succ (hi.2.trans_le (min_le_left _ _))⟩

private theorem choices_lt (s h r v : ℕ) : choices s h r v < 2^(s*h+1) := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  apply Bool.eq_false_iff.mpr
  intro ht
  exact (not_le_of_gt (Nat.lt_of_succ_le hi)) (choices_live ht).2

private theorem firstOffset_refine (row : Rows) {s last i : ℕ} (hi : i ≤ s*last) :
    let v := firstOffsetMask s last
    refineTail row i [0] (v ^^^ (v &&& (2^(i+1)-1))) = firstOffsetSuffix s last i := by
  change firstOffsetMask s last ^^^ (firstOffsetMask s last &&& (2^(i+1)-1)) =
    firstOffsetSuffix s last i
  apply Nat.eq_of_testBit_eq
  intro j
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one, firstOffsetSuffix_bit hi]
  by_cases hj : j < i+1
  · simp [hj, show ¬ i < j by omega]
  · simp [hj, firstOffsetMask_bit, show i < j by omega, show 0 < j by omega]

/-- Exact decomposition of a positive reference search into its feasible
first offsets. The branch masks use a literal contiguous suffix. -/
theorem check_eq_true_iff_firstOffset_live {row : Rows} {s last : ℕ}
    (hs : 0 < s) (hl : 0 < last) :
    check row s last = true ↔
      ∀ i, (choices s 1 (last-1) (firstOffsetMask s last)).testBit i = true →
        firstOffsetBranch row s last i = true := by
  cases last with
  | zero => omega
  | succ r =>
    let v := firstOffsetMask s (r+1)
    have cap : 1 < s*(r+1)+1 := Nat.succ_lt_succ (Nat.mul_pos hs (Nat.succ_pos r))
    have hp : 2 < 2^(s*(r+1)+1) := by
      simpa using Nat.pow_lt_pow_of_lt (a := 2) (by decide) cap
    have hv : v ≠ 0 := Nat.ne_of_gt (Nat.sub_pos_of_lt hp)
    let f := fun i => walk row s r (i::[0])
      (refineTail row i [0] (v ^^^ (v &&& (2^(i+1)-1))))
    have hcheck : check row s (r+1) = bits f (s+1) (choices s 1 r v) := by
      unfold check
      change walk row s (r+1) [0] v = _
      rw [walk, if_neg (by simpa only [beq_iff_eq] using hv)]
      simp [f]
    have hf (i : ℕ) (hi : (choices s 1 r v).testBit i = true) :
        f i = firstOffsetBranch row s (r+1) i := by
      have hm : i ≤ s := by simpa using (choices_live hi).2
      have ismall := hm.trans (Nat.le_mul_of_pos_right s (Nat.succ_pos r))
      unfold f firstOffsetBranch
      rw [firstOffset_refine row ismall]
      simp
    rw [hcheck]
    change bits f (s+1) (choices s 1 r v) = true ↔
      ∀ i, (choices s 1 r v).testBit i = true → firstOffsetBranch row s (r+1) i = true
    constructor
    · intro pass i hi
      rw [← hf i hi]
      exact bits_ok hi pass
    · intro pass
      apply bits_complete_of_lt f (by simpa using choices_lt s 1 r v)
      intro i hi
      rw [hf i hi]
      exact pass i hi

/-- Checking every first offset in the first stride is a sound sufficient
condition; no arithmetic assumptions or unverified pruning are used. -/
theorem check_of_firstOffsetBranches {row : Rows} {s last : ℕ}
    (hs : 0 < s) (hl : 0 < last)
    (branches : ∀ i, 1 ≤ i → i ≤ s → firstOffsetBranch row s last i = true) :
    check row s last = true := by
  apply (check_eq_true_iff_firstOffset_live hs hl).mpr
  intro i hi
  obtain ⟨hbit, hs'⟩ := choices_live hi
  rw [firstOffsetMask_bit, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq] at hbit
  exact branches i hbit.2 (by simpa using hs')

/-- A first-offset covering certificate joins a checked traversal to the
independently justified arithmetic rows. Argument order follows Certificate. -/
theorem certificate_of_firstOffsetBranches {row : Rows} {s last : ℕ}
    (hs : 0 < s) (hl : 0 < last)
    (branches : ∀ i, 1 ≤ i → i ≤ s → firstOffsetBranch row s last i = true)
    (arith : StrongRudin.Arithmetic last s row) : StrongRudin.Certificate last s :=
  ⟨row, check_of_firstOffsetBranches hs hl branches, arith⟩

theorem certificate20_101_of_firstOffsetBranches {row : Rows}
    (branches : ∀ i, 1 ≤ i → i ≤ 101 → firstOffsetBranch row 101 20 i = true)
    (arith : StrongRudin.Arithmetic 20 101 row) : StrongRudin.Certificate 20 101 :=
  certificate_of_firstOffsetBranches (by decide) (by decide) branches arith

theorem certificate8_12_of_firstOffsetBranches {row : Rows}
    (branches : ∀ i, 1 ≤ i → i ≤ 12 → firstOffsetBranch row 12 8 i = true)
    (arith : StrongRudin.Arithmetic 8 12 row) : StrongRudin.Certificate 8 12 :=
  certificate_of_firstOffsetBranches (by decide) (by decide) branches arith

end StrongRudin.Search

#print axioms StrongRudin.Search.bits_complete_of_lt
#print axioms StrongRudin.Search.check_eq_true_iff_firstOffset_live
#print axioms StrongRudin.Search.certificate20_101_of_firstOffsetBranches
#print axioms StrongRudin.Search.certificate8_12_of_firstOffsetBranches
