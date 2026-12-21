import StrongRudin.RefinementReplay
import StrongRudin.ShapeLift

/-! Only ordered, bounded quartet reads need a comparison between the
production and conservatively specified replay tables. -/
namespace StrongRudin.Search.Compact

/-- The reversed prefix and all live offsets lie in this interval. -/
def StateWindow (lo hi : Nat) (p : List Nat) (v : Nat) : Prop :=
  (∀ i ∈ p, lo ≤ i ∧ i ≤ hi) ∧
    ∀ b, v.testBit b = true → lo ≤ b ∧ b ≤ hi

/-- The live mask contains only offsets strictly after the prefix. -/
def Ahead (p : List Nat) (v : Nat) : Prop :=
  ∀ i ∈ p, ∀ b, v.testBit b = true → i < b


/-- For a nonempty tail, its actual greatest live offset is a valid
upper endpoint for every subsequent production row read. -/
theorem stateWindow_of_live_max {lo v : Nat} {p : List Nat}
    (hn : v ≠ 0) (ahead : Ahead p v)
    (floorp : ∀ i ∈ p, lo ≤ i)
    (floorv : ∀ a, v.testBit a = true → lo ≤ a) :
    StateWindow lo v.log2 p v := by
  refine ⟨?_, ?_⟩
  · intro i hi
    exact ⟨floorp i hi,
      Nat.le_of_lt (ahead i hi v.log2 (Nat.testBit_log2 hn))⟩
  · intro b hb
    exact ⟨floorv b hb, (Nat.le_log2 hn).mpr (Nat.ge_two_pow_of_testBit hb)⟩

/-- Compare only proper ordered quartet offsets up to the window span. -/
def WindowRowSub (span : Nat) (prod over : Rows) : Prop :=
  ∀ b c d, 0 < b → b < c → c < d → d ≤ span →
    (prod b c).testBit d = true → (over b c).testBit d = true

private theorem restrict_bit_window {f : Nat → Nat} {p : List Nat} {v b : Nat} :
    (restrict f p v).testBit b = true ↔
      v.testBit b = true ∧ ∀ i ∈ p, (f i).testBit b = true := by
  induction p generalizing v with
  | nil => simp [restrict]
  | cons j p ih =>
    rw [restrict, ih, Nat.testBit_and, Bool.and_eq_true]
    simp only [List.forall_mem_cons]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

private theorem refine_bit_source {row : Rows} {p : List Nat} {a b v : Nat}
    (h : (refineTail row a p v).testBit b = true) : v.testBit b = true := by
  induction p generalizing v with
  | nil => exact h
  | cons j p ih =>
    rw [refineTail] at h
    exact (restrict_bit_window.mp (ih h)).1

private theorem refine_bit_transfer {prod over : Rows} {a b v w : Nat}
    {p : List Nat} (ord : p.Pairwise (· > ·))
    (base : v.testBit b = true → w.testBit b = true)
    (pair : ∀ i ∈ p, ∀ j ∈ p, i < j →
      (prod (j-i) (a-i)).testBit (b-i) = true →
        (over (j-i) (a-i)).testBit (b-i) = true)
    (h : (refineTail prod a p v).testBit b = true) :
    (refineTail over a p w).testBit b = true := by
  induction p generalizing v w with
  | nil => exact base h
  | cons j p ih =>
    obtain ⟨hp, hrest⟩ := List.pairwise_cons.mp ord
    rw [refineTail] at h ⊢
    apply ih hrest _ _ h
    · intro hb
      obtain ⟨hv, ht⟩ := restrict_bit_window.mp hb
      apply restrict_bit_window.mpr
      refine ⟨base hv, ?_⟩
      intro i hi
      have hh := ht i hi
      rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hh ⊢
      exact ⟨hh.1, pair i (List.mem_cons_of_mem _ hi) j (by simp) (hp i hi) hh.2⟩
    · intro i hi k hk hik ht
      exact pair i (List.mem_cons_of_mem _ hi) k (List.mem_cons_of_mem _ hk) hik ht

private theorem clear_bit_spec {v a b : Nat} :
    (v ^^^ (v &&& (2^(a+1)-1))).testBit b = true ↔
      v.testBit b = true ∧ a < b := by
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one]
  by_cases h : b < a+1
  · simp [h, show ¬ a < b by omega]
  · simp [h, show a < b by omega]

theorem advance_live_from_old {row : Rows} {p : List Nat} {v a b : Nat}
    (h : (advance row a p v).testBit b = true) : v.testBit b = true ∧ a < b := by
  have hr : (refineTail row a p (v ^^^ (v &&& (2^(a+1)-1)))).testBit b = true := h
  exact clear_bit_spec.mp (refine_bit_source hr)

private theorem choices_stays_live {s h r v a : Nat}
    (h : (choices s h r v).testBit a = true) : v.testBit a = true := by
  cases r <;> simp only [choices, Nat.testBit_and, Bool.and_eq_true] at h <;> exact h.1

/-- A selected next offset reads only translated ordered quartets with
all four labels in the declared interval, hence last index at most hi-lo. -/
theorem advance_maskSub_in_window {prod over : Rows} {lo hi v w a : Nat}
    {p : List Nat} (rows : WindowRowSub (hi-lo) prod over)
    (old : StateWindow lo hi p v) (ord : p.Pairwise (· > ·))
    (ahead : Ahead p v) (alive : v.testBit a = true)
    (mask : MaskSub v w) :
    MaskSub (advance prod a p v) (advance over a p w) := by
  intro b hb
  obtain ⟨hb0, hab⟩ := advance_live_from_old hb
  have bound := (old.2 b hb0).2
  unfold advance at hb ⊢
  apply refine_bit_transfer ord _ _ hb
  · intro h
    obtain ⟨hv, ha⟩ := clear_bit_spec.mp h
    exact clear_bit_spec.mpr ⟨mask b hv, ha⟩
  · intro i hi' j hj hij hprod
    have hja := ahead j hj a alive
    have hlo := (old.1 i hi').1
    exact rows _ _ _ (by omega) (by omega) (by omega) (by omega) hprod

private theorem state_window_step {row : Rows} {lo hi v a : Nat} {p : List Nat}
    (h : StateWindow lo hi p v) (ha : v.testBit a = true) :
    StateWindow lo hi (a::p) (advance row a p v) := by
  refine ⟨?_, ?_⟩
  · intro i hi'
    rcases List.mem_cons.mp hi' with he | hp
    · subst i
      exact h.2 a ha
    · exact h.1 i hp
  · exact fun b hb => h.2 b (advance_live_from_old hb).1

private theorem ahead_step {row : Rows} {v a : Nat} {p : List Nat}
    (h : Ahead p v) : Ahead (a::p) (advance row a p v) := by
  intro i hi b hb
  obtain ⟨hl, hab⟩ := advance_live_from_old hb
  rcases List.mem_cons.mp hi with he | hp
  · subst i
    exact hab
  · exact h i hp b hl

/-- There is no simulation obligation for the larger replay state.
Only the production path must stay inside the finite interval. -/
theorem Path.weaken_in_window {prod over : Rows} {s r lo hi v : Nat} {p : List Nat}
    (path : Path prod s r p v) (rows : WindowRowSub (hi-lo) prod over)
    (window : StateWindow lo hi p v) (ord : p.Pairwise (· > ·))
    (ahead : Ahead p v) {w : Nat} (mask : MaskSub v w) : Path over s r p w := by
  induction path generalizing w with
  | done => exact .done
  | @step r p v a live tail ih =>
    have ha := choices_stays_live live
    have hp : (a::p).Pairwise (· > ·) :=
      List.pairwise_cons.mpr ⟨fun i hi => ahead i hi a ha, ord⟩
    exact .step a (choices_maskSub mask s p.length r a live)
      (ih (state_window_step window ha) hp (ahead_step ahead)
        (advance_maskSub_in_window rows window ord ahead ha mask))

/-- A successful conservative replay proves the literal production
walk. Row comparisons outside the translated interval are irrelevant. -/
theorem walk_success_in_window {prod over : Rows} {s r lo hi v w : Nat} {p : List Nat}
    (rows : WindowRowSub (hi-lo) prod over)
    (window : StateWindow lo hi p v) (ord : p.Pairwise (· > ·))
    (ahead : Ahead p v) (mask : MaskSub v w)
    (good : walk over s r p w = true) : walk prod s r p v = true := by
  cases bad : walk prod s r p v
  · have fp := (path_of_walk_false bad).weaken_in_window rows window ord ahead mask
    have fw := walk_false_of_path fp
    rw [good] at fw
    contradiction
  · rfl

private theorem initial_range {B a : Nat}
    (h : (2^(B+1)-2 : Nat).testBit a = true) : 0 < a ∧ a ≤ B := by
  rw [Nat.testBit_two_pow_sub_succ (x := 1) (Nat.one_lt_two_pow' _),
    Bool.and_eq_true, decide_eq_true_eq] at h
  have hn : a ≠ 0 := fun h0 => by subst a; simp at h
  exact ⟨by omega, by omega⟩

theorem check_success_in_window {prod over : Rows} {s last : Nat}
    (rows : WindowRowSub (s*last) prod over) (good : check over s last = true) :
    check prod s last = true := by
  let v := 2^(s*last+1)-2
  change walk prod s last [0] v = true
  have win : StateWindow 0 (s*last) [0] v := by
    refine ⟨by simp, fun b hb => ⟨Nat.zero_le _, (initial_range hb).2⟩⟩
  have ah : Ahead [0] v := by
    intro i h b hb
    simp only [List.mem_singleton] at h
    subst i
    exact (initial_range hb).1
  exact walk_success_in_window (by simpa using rows) win (by simp) ah
    (MaskSub.refl _) good

/-- Only explicitly supplied normalized keys are cut. Missing keys
always stay live within the declared row span. -/
def keepExcept (cuts : List Shape) (k : Shape) : Bool :=
  decide (k ∉ cuts)

theorem rowsFromKeys_except_unlisted {cuts : List Shape} {span b c d : Nat}
    (hd : d ≤ span) (hm : key b c d ∉ cuts) :
    ((rowsFromKeys (keepExcept cuts) span) b c).testBit d = true := by
  simp [rowsFromKeys, shapeBits_testBit, keepExcept, Nat.lt_succ_of_le hd, hm]

/-- Check only the cuts the conservative replay actually references.
Every other production zero may remain a one in the replay table. -/
theorem windowRowSub_of_referenced_cuts {prod : Rows} {cuts : List Shape}
    {span tableCap : Nat} (bound : span ≤ tableCap)
    (declared : ∀ b c d, 0 < b → b < c → c < d → d ≤ span →
      key b c d ∈ cuts → (prod b c).testBit d = false) :
    WindowRowSub span prod (rowsFromKeys (keepExcept cuts) tableCap) := by
  intro b c d hb hbc hcd hd hp
  apply rowsFromKeys_except_unlisted (Nat.le_trans hd bound)
  intro hm
  have hbad := declared b c d hb hbc hcd hd hm
  rw [hp] at hbad
  contradiction

/-- The corresponding production-table walk needs only the explicitly
listed normalized cuts checked for proper translated reads in the window. -/
theorem walk_success_of_referenced_cuts {prod : Rows} {cuts : List Shape}
    {s r lo hi v w tableCap : Nat} {p : List Nat}
    (bound : hi-lo ≤ tableCap)
    (declared : ∀ b c d, 0 < b → b < c → c < d → d ≤ hi-lo →
      key b c d ∈ cuts → (prod b c).testBit d = false)
    (window : StateWindow lo hi p v) (ord : p.Pairwise (· > ·))
    (ahead : Ahead p v) (mask : MaskSub v w)
    (good : walk (rowsFromKeys (keepExcept cuts) tableCap) s r p w = true) :
    walk prod s r p v = true :=
  walk_success_in_window (windowRowSub_of_referenced_cuts bound declared)
    window ord ahead mask good


/-- Given only the explicitly used normalized keys, inspect the two
translated production bits for each possible positive dilation.
A cut of normalized span D requires at most 2*floor(span/D) bit probes. -/
def verifyCutSnippets (prod : Rows) (cuts : List Shape) (span : Nat) : Bool :=
  cuts.all fun k =>
    let (B, C, D) := k
    (List.range (span / D)).all fun n =>
      let g := n+1
      !(prod (g*B) (g*C)).testBit (g*D) &&
        !(prod (g*(D-C)) (g*(D-B))).testBit (g*D)

private theorem bool_false_of_not_true {x : Bool} (h : (!x) = true) : x = false := by
  cases x <;> simp_all

/-- A complete check of the snippets supplies precisely the needed
finite row agreement. It does not enumerate all possible triples or
test any bit whose normalized key is absent from the cut list. -/
theorem declared_of_verified_cutSnippets {prod : Rows} {cuts : List Shape} {span : Nat}
    (good : verifyCutSnippets prod cuts span = true) :
    ∀ b c d, 0 < b → b < c → c < d → d ≤ span →
      key b c d ∈ cuts → (prod b c).testBit d = false := by
  intro b c d hb hbc hcd hd hk
  obtain ⟨g, hg, hgkey⟩ := key_lift (by omega : b ≤ d) (by omega : c ≤ d) (by omega : 0 < d)
  rcases keyEq : key b c d with ⟨B,C,D⟩
  rw [keyEq] at hgkey hk
  have len : d = g*D := hgkey.elim (fun h => h.2.2) (fun h => h.2.2)
  have hD : 0 < D := by
    cases D with
    | zero => simp at len; omega
    | succ D => exact Nat.succ_pos _
  have lim : g ≤ span / D := (Nat.le_div_iff_mul_le hD).mpr (by simpa [← len] using hd)
  unfold verifyCutSnippets at good
  have hlist := List.all_eq_true.mp good (B,C,D) hk
  have hn : g-1 ∈ List.range (span / D) := List.mem_range.mpr (by omega)
  have hbith := List.all_eq_true.mp hlist (g-1) hn
  change (!(prod ((g-1+1)*B) ((g-1+1)*C)).testBit ((g-1+1)*D) &&
      !(prod ((g-1+1)*(D-C)) ((g-1+1)*(D-B))).testBit ((g-1+1)*D)) = true at hbith
  rw [show g-1+1 = g by omega, Bool.and_eq_true] at hbith
  rcases hgkey with ⟨h1,h2,h3⟩ | ⟨h1,h2,h3⟩
  · rw [h1,h2,h3]
    exact bool_false_of_not_true hbith.1
  · rw [h1,h2,h3]
    exact bool_false_of_not_true hbith.2

/-- First-offset and deeper replay states may use a sparse, checked
subset of the production exclusions. The checked probe span is hi-lo. -/
theorem walk_success_of_verified_cutSnippets {prod : Rows} {cuts : List Shape}
    {s r lo hi v w tableCap : Nat} {p : List Nat}
    (bound : hi-lo ≤ tableCap) (snips : verifyCutSnippets prod cuts (hi-lo) = true)
    (window : StateWindow lo hi p v) (ord : p.Pairwise (· > ·))
    (ahead : Ahead p v) (mask : MaskSub v w)
    (good : walk (rowsFromKeys (keepExcept cuts) tableCap) s r p w = true) :
    walk prod s r p v = true :=
  walk_success_of_referenced_cuts bound (declared_of_verified_cutSnippets snips)
    window ord ahead mask good

/-- A sparse checked table and a successful replay suffice for the
literal original check, even when the production table is much larger. -/
theorem check_success_of_verified_cutSnippets {prod : Rows} {cuts : List Shape}
    {s last tableCap : Nat} (bound : s*last ≤ tableCap)
    (snips : verifyCutSnippets prod cuts (s*last) = true)
    (good : check (rowsFromKeys (keepExcept cuts) tableCap) s last = true) :
    check prod s last = true :=
  check_success_in_window
    (windowRowSub_of_referenced_cuts bound (declared_of_verified_cutSnippets snips)) good

end StrongRudin.Search.Compact

#print axioms StrongRudin.Search.Compact.stateWindow_of_live_max
#print axioms StrongRudin.Search.Compact.advance_maskSub_in_window
#print axioms StrongRudin.Search.Compact.Path.weaken_in_window
#print axioms StrongRudin.Search.Compact.walk_success_in_window
#print axioms StrongRudin.Search.Compact.check_success_in_window
#print axioms StrongRudin.Search.Compact.rowsFromKeys_except_unlisted
#print axioms StrongRudin.Search.Compact.windowRowSub_of_referenced_cuts
#print axioms StrongRudin.Search.Compact.walk_success_of_referenced_cuts
#print axioms StrongRudin.Search.Compact.declared_of_verified_cutSnippets
#print axioms StrongRudin.Search.Compact.walk_success_of_verified_cutSnippets
#print axioms StrongRudin.Search.Compact.check_success_of_verified_cutSnippets
