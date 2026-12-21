import StrongRudin.CompactCoverage

/-! Tightening quartet rows or shrinking the live tail preserves an
accepted traversal on the same reversed prefix. -/
namespace StrongRudin.Search.Compact

/-- Bitwise inclusion, not merely numerical comparison of the masks. -/
def MaskSub (small large : Nat) : Prop :=
  ∀ j, small.testBit j = true → large.testBit j = true

/-- Each retained quartet in the tighter table is retained in the old table. -/
def RowSub (tight wide : Rows) : Prop :=
  ∀ b c, MaskSub (tight b c) (wide b c)

theorem MaskSub.refl (v : Nat) : MaskSub v v := fun _ h => h

theorem RowSub.refl (row : Rows) : RowSub row row := fun _ _ => MaskSub.refl _

private theorem log2_mono_of_maskSub {v w : Nat} (h : MaskSub v w) :
    v.log2 ≤ w.log2 := by
  by_cases hv : v = 0
  · simp [hv]
  have hw : w ≠ 0 := by
    intro hz
    have hh := h _ (Nat.testBit_log2 hv)
    simp [hz] at hh
  exact (Nat.le_log2 hw).mpr (Nat.ge_two_pow_of_testBit (h _ (Nat.testBit_log2 hv)))

private theorem and_maskSub {v v' w w' : Nat} (hv : MaskSub v v') (hw : MaskSub w w') :
    MaskSub (v &&& w) (v' &&& w') := by
  intro j hj
  rw [Nat.testBit_and, Bool.and_eq_true] at hj ⊢
  exact ⟨hv j hj.1, hw j hj.2⟩

private theorem low_maskSub {n m : Nat} (h : n ≤ m) :
    MaskSub (2^n-1) (2^m-1) := by
  intro j hj
  rw [Nat.testBit_two_pow_sub_one, decide_eq_true_eq] at hj ⊢
  exact Nat.lt_of_lt_of_le hj h

/-- If a next offset was possible in a restricted tail, it was also
possible before restriction, including the greedy backwards reservation. -/
theorem choices_maskSub {v w : Nat} (h : MaskSub v w) (s h₀ r : Nat) :
    MaskSub (choices s h₀ r v) (choices s h₀ r w) := by
  induction r generalizing h₀ with
  | zero =>
    rw [choices, choices]
    exact and_maskSub h (MaskSub.refl _)
  | succ r ih =>
    rw [choices, choices]
    apply and_maskSub h
    apply low_maskSub
    exact Nat.le_min_of_le_of_le (Nat.min_le_left _ _)
      (Nat.le_trans (Nat.min_le_right _ _) (log2_mono_of_maskSub (ih (h₀+1))))

private theorem shift_maskSub {v w : Nat} (h : MaskSub v w) (i : Nat) :
    MaskSub (v <<< i) (w <<< i) := by
  intro j hj
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hj ⊢
  exact ⟨hj.1, h _ hj.2⟩

private theorem restrict_maskSub {f f' : Nat → Nat} (h : ∀ a, MaskSub (f a) (f' a))
    (p : List Nat) {v w : Nat} (hvw : MaskSub v w) :
    MaskSub (restrict f p v) (restrict f' p w) := by
  induction p generalizing v w with
  | nil => exact hvw
  | cons a p ih =>
    exact ih (and_maskSub hvw (h a))

private theorem refine_maskSub {tight wide : Rows} (h : RowSub tight wide)
    (a : Nat) (p : List Nat) {v w : Nat} (hvw : MaskSub v w) :
    MaskSub (refineTail tight a p v) (refineTail wide a p w) := by
  induction p generalizing v w with
  | nil => exact hvw
  | cons j p ih =>
    exact ih (restrict_maskSub (fun i => shift_maskSub (h (j-i) (a-i)) i) p hvw)

private theorem clear_maskSub (a : Nat) {v w : Nat} (h : MaskSub v w) :
    MaskSub (v ^^^ (v &&& (2^(a+1)-1))) (w ^^^ (w &&& (2^(a+1)-1))) := by
  intro b hb
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one] at hb ⊢
  by_cases hab : b < a+1
  · simp [hab] at hb
  · have ht : v.testBit b = true := by simpa [hab] using hb
    simpa [hab] using h b ht

/-- The exact reference update preserves tail inclusion, even when the
rows change. This is purely bit-level and needs no prefix order hypothesis. -/
theorem advance_maskSub {tight wide : Rows} (h : RowSub tight wide)
    (a : Nat) (p : List Nat) {v w : Nat} (hvw : MaskSub v w) :
    MaskSub (advance tight a p v) (advance wide a p w) :=
  refine_maskSub h a p (clear_maskSub a hvw)

/-- Every surviving path in a tighter traversal is an old surviving
path with the same selected offsets. -/
theorem Path.weaken {tight wide : Rows} {s r : Nat} {p : List Nat} {v : Nat}
    (path : Path tight s r p v) (h : RowSub tight wide)
    {w : Nat} (hvw : MaskSub v w) : Path wide s r p w := by
  induction path generalizing w with
  | done => exact .done
  | @step r p v a live tail ih =>
    exact .step a (choices_maskSub hvw s p.length r a live)
      (ih (advance_maskSub h a p hvw))

private theorem choices_of_live {v a s h r : Nat}
    (hl : (choices s h r v).testBit a = true) : v.testBit a = true := by
  cases r <;> simp only [choices, Nat.testBit_and, Bool.and_eq_true] at hl <;> exact hl.1

private theorem bits_reaches {f : Nat → Bool} {n v a : Nat}
    (live : v.testBit a = true) (pass : bits f n v = true) : f a = true := by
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

/-- A path is precisely a witnessed false return from the reference walk. -/
theorem walk_false_of_path {row : Rows} {s r : Nat} {p : List Nat} {v : Nat}
    (path : Path row s r p v) : walk row s r p v = false := by
  induction path with
  | done => rfl
  | @step r p v a live tail ih =>
    have hv : v ≠ 0 := by
      intro hz
      have hh := choices_of_live live
      simp [hz] at hh
    apply Bool.eq_false_iff.mpr
    intro good
    rw [walk, if_neg (by simpa only [beq_iff_eq] using hv)] at good
    let f := fun b => walk row s r (b::p) (advance row b p v)
    have hc : f a = true := bits_reaches (f := f) live good
    change f a = false at ih
    rw [ih] at hc
    contradiction

theorem walk_eq_false_iff_path {row : Rows} {s r : Nat} {p : List Nat} {v : Nat} :
    walk row s r p v = false ↔ Path row s r p v :=
  ⟨path_of_walk_false, walk_false_of_path⟩

/-- On the same state prefix, tightening permitted quartet rows or
shrinking the tail cannot invalidate an accepted search. No prefix order
hypothesis is required for this Boolean implication; arbitrary prefixes
are covered. Actual graph interpretations still need their own order. -/
theorem walk_success_of_restriction {tight wide : Rows} {s r : Nat} {p : List Nat}
    {v w : Nat} (hrow : RowSub tight wide) (hmask : MaskSub v w)
    (good : walk wide s r p w = true) : walk tight s r p v = true := by
  cases bad : walk tight s r p v
  · have bad' := walk_false_of_path ((path_of_walk_false bad).weaken hrow hmask)
    rw [good] at bad'
    contradiction
  · rfl

/-- Splice independently checked children into the exact original parent
search. The hypotheses range only over the reference legal next bits. -/
theorem walk_success_of_all_children {row : Rows} {s r : Nat} {p : List Nat} {v : Nat}
    (children : ∀ a, (choices s p.length r v).testBit a = true →
      walk row s r (a::p) (advance row a p v) = true) :
    walk row s (r+1) p v = true := by
  cases bad : walk row s (r+1) p v
  · cases path_of_walk_false bad with
    | step a live tail =>
      have hb := walk_false_of_path tail
      rw [children a live] at hb
      contradiction
  · rfl

/-- The same restriction of a whole table preserves the reference check. -/
theorem check_success_of_row_restriction {tight wide : Rows} {s last : Nat}
    (hrow : RowSub tight wide) (good : check wide s last = true) :
    check tight s last = true :=
  walk_success_of_restriction hrow (MaskSub.refl _) good

/-- Each genuinely live child may reuse a successful certificate on any
bitwise larger tail and row table, but its prefix and remaining depth
are kept exactly. -/
theorem walk_success_of_child_overapproximations {row : Rows} {s r : Nat}
    {p : List Nat} {v : Nat}
    (children : ∀ a, (choices s p.length r v).testBit a = true →
      ∃ wide w, RowSub row wide ∧ MaskSub (advance row a p v) w ∧
        walk wide s r (a::p) w = true) :
    walk row s (r+1) p v = true := by
  apply walk_success_of_all_children
  intro a ha
  obtain ⟨wide, w, hrow, hmask, good⟩ := children a ha
  exact walk_success_of_restriction hrow hmask good

namespace Demo

def wide : Rows := fun _ _ => 2^6
def tight : Rows := fun _ _ => 0

theorem wide_accepts : walk wide 2 2 [1,0] 28 = true := by
  apply walk_success_of_all_children
  intro a ha
  have hv : choices 2 [1,0].length 1 28 = 12 := by decide +kernel
  rw [hv] at ha
  have hle : a < 4 := by
    apply Classical.byContradiction
    intro hn
    have hpow : 2^4 ≤ 2^a := Nat.pow_le_pow_of_le (a := 2) (by decide) (by omega)
    have hlo := Nat.ge_two_pow_of_testBit ha
    omega
  have casesA : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by omega
  rcases casesA with h | h | h | h <;> subst a
  · exact False.elim (Bool.noConfusion ha)
  · exact False.elim (Bool.noConfusion ha)
  · decide +kernel
  · decide +kernel

theorem genuine_child : (choices 2 2 1 28).testBit 2 = true := by decide +kernel

theorem tighter_accepts : walk tight 2 2 [1,0] 20 = true := by
  apply walk_success_of_restriction (wide := wide) (w := 28) _ _ wide_accepts
  · intro i j k hk
    simp [tight] at hk
  · intro k hk
    have hm : 20 &&& 28 = (20 : Nat) := by decide +kernel
    have h := congrArg (fun v => Nat.testBit v k) hm
    rw [Nat.testBit_and, hk] at h
    simpa using h

theorem strict_changes : (wide 1 2).testBit 6 = true ∧
    (tight 1 2).testBit 6 = false ∧
    (28 : Nat).testBit 3 = true ∧ (20 : Nat).testBit 3 = false := by decide +kernel

end Demo
end StrongRudin.Search.Compact

#print axioms StrongRudin.Search.Compact.choices_maskSub
#print axioms StrongRudin.Search.Compact.advance_maskSub
#print axioms StrongRudin.Search.Compact.walk_eq_false_iff_path
#print axioms StrongRudin.Search.Compact.walk_success_of_restriction
#print axioms StrongRudin.Search.Compact.walk_success_of_all_children
#print axioms StrongRudin.Search.Compact.check_success_of_row_restriction
#print axioms StrongRudin.Search.Compact.walk_success_of_child_overapproximations
#print axioms StrongRudin.Search.Compact.Demo.wide_accepts
#print axioms StrongRudin.Search.Compact.Demo.tighter_accepts
#print axioms StrongRudin.Search.Compact.Demo.strict_changes
