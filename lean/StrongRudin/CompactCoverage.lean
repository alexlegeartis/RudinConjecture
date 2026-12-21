import StrongRudin.Checker
import Lean

local notation "ℕ" => Nat

namespace StrongRudin.Search.Compact

private theorem bits_ok {f : Nat → Bool} {n v a : Nat} (live : v.testBit a = true)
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

private def ok (row : Rows) (i j a d : Nat) : Bool :=
  (row (j-i) (a-i)).testBit (d-i)
def firstOffsetMask (stride last : ℕ) : ℕ :=
  2^(stride*last+1)-2

/-- The mask left after the first selected positive offset. -/
def firstOffsetSuffix (stride last i : ℕ) : ℕ :=
  2^(stride*last+1)-2^(i+1)

/-- The reference walk after the fixed first offset, with exactly two
selected offsets and hence no quartet refinement yet. -/
def firstOffsetWalk (row : Rows) (stride last i : ℕ) : Bool :=
  walk row stride (last-1) [i,0] (firstOffsetSuffix stride last i)

private theorem firstOffsetSuffix_bit {s last i : ℕ} (hi : i ≤ s*last) (j : ℕ) :
    (firstOffsetSuffix s last i).testBit j =
      (decide (j < s*last+1) && decide (i < j)) := by
  have hp : 2^(i+1) ≤ 2^(s*last+1) := Nat.pow_le_pow_of_le (by decide) (by omega)
  have hpos := Nat.two_pow_pos (i+1)
  have hsub : 2^(i+1) = (2^(i+1)-1)+1 := by omega
  unfold firstOffsetSuffix
  rw [show 2^(s*last+1) - 2^(i+1) = 2^(s*last+1) - ((2^(i+1)-1)+1) by omega]
  rw [Nat.testBit_two_pow_sub_succ (by omega), Nat.testBit_two_pow_sub_one]
  by_cases hj : j < i+1
  · simp [hj, show ¬i < j by omega]
  · simp [hj, show i < j by omega]

/-- Enumerating the highest set bit first takes at most the number of bit
positions in the mask, with no hypothesis on how many are actually live. -/
private theorem bits_complete_of_lt (f : ℕ → Bool) {fuel v : ℕ}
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
      apply Classical.byContradiction
      intro hn
      have hp : 2^(fuel+1) ≤ 2^v.log2 := Nat.pow_le_pow_of_le (by decide) (by omega)
      exact (Nat.not_le_of_gt size) (Nat.le_trans hp lv.1)
    have hclear : v ^^^ (2^v.log2) < 2^fuel := by
      apply Nat.lt_pow_two_of_testBit
      intro j hj
      by_cases he : v.log2 = j
      · subst j
        simp [Nat.testBit_log2 hv]
      · have hp : 2^(v.log2+1) ≤ 2^j := Nat.pow_le_pow_of_le (by decide) (by omega)
        have hz := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le lv.2 hp)
        simp [hz, he]
    rw [bits, if_neg (by simpa only [beq_iff_eq] using hv)]
    apply Bool.and_eq_true_iff.mpr
    refine ⟨pass _ (Nat.testBit_log2 hv), ih hclear ?_⟩
    intro j hj
    by_cases he : v.log2 = j
    · subst j
      simp [Nat.testBit_log2 hv] at hj
    · exact pass j (by simpa [he] using hj)



/-! A compact replay can advance every legal next offset or certify that
the current tail is too small (with or without a fixed-pair coloring).
The verifier always computes prefixes and masks itself. -/


/-- An abstract proof instruction. Node labels and the source of
instructions do not enter soundness. -/
inductive Rule (σ : Type) where
  | cap
  | color (i j bins : Nat) (label : Nat → Nat)
  | split (children : Nat → σ)

/-- All live offsets, enumerated without trusting an explicit list. -/
def liveOffsets (v : Nat) : List Nat :=
  (List.range (v.log2+1)).filter (fun i => v.testBit i)

theorem mem_liveOffsets {v i : Nat} : i ∈ liveOffsets v ↔ v.testBit i = true := by
  constructor
  · exact fun h => (List.mem_filter.mp h).2
  · intro hit
    have hv : v ≠ 0 := by intro hz; simp [hz] at hit
    exact List.mem_filter.mpr ⟨List.mem_range.mpr
      (Nat.lt_succ_of_le ((Nat.le_log2 hv).mpr (Nat.ge_two_pow_of_testBit hit))), hit⟩

/-- Check the coloring against every live pair of offsets and the actual
rows. The two fixed offsets must already belong to the prefix. -/
def colorPass (row : Rows) (r : Nat) (p : List Nat) (v i j bins : Nat)
    (label : Nat → Nat) : Bool :=
  decide (i ∈ p ∧ j ∈ p ∧ i < j ∧ bins < r) &&
    (liveOffsets v).all (fun a => decide (label a < bins) &&
      (liveOffsets v).all (fun b =>
        if a < b ∧ label a = label b then !ok row i j a b else true))

/-- Only rows for the fixed old pair and pairs of live offsets can
influence a color certificate. -/
theorem colorPass_congr {row row' : Rows} {r v i j bins : Nat} {p : List Nat}
    {label : Nat → Nat}
    (same : ∀ a ∈ liveOffsets v, row (j-i) (a-i) = row' (j-i) (a-i)) :
    colorPass row r p v i j bins label = colorPass row' r p v i j bins label := by
  unfold colorPass
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor <;> intro h a ha
  · simpa only [ok, ← same a ha] using h a ha
  · simpa only [ok, same a ha] using h a ha

/-- Identical to the reference walk's update, including all translated
row intersections and the clearing of offsets at or below a. -/
def advance (row : Rows) (a : Nat) (p : List Nat) (v : Nat) : Nat :=
  refineTail row a p (v ^^^ (v &&& (2^(a+1)-1)))

/-- Bounded certificate check. A missing subtree is safely represented by
exhausted fuel, and it cannot count as a successful check. -/
def pass {σ : Type} (row : Rows) (s : Nat) (instructions : σ → Rule σ) :
    Nat → σ → Nat → List Nat → Nat → Bool
  | 0, _, _, _, _ => false
  | fuel+1, node, r, p, v =>
    match instructions node with
    | .cap => decide ((liveOffsets v).length < r)
    | .color i j bins label => colorPass row r p v i j bins label
    | .split children =>
      match r with
      | 0 => false
      | n+1 =>
        bits (fun a => pass row s instructions fuel (children a) n (a::p) (advance row a p v))
          (s*p.length+1) (choices s p.length n v)

private theorem choices_live {s h r v a : Nat}
    (ha : (choices s h r v).testBit a = true) : v.testBit a = true := by
  cases r <;> simp only [choices, Nat.testBit_and, Bool.and_eq_true] at ha <;> exact ha.1

private theorem choices_width (s h r v : Nat) : choices s h r v < 2^(s*h+1) := by
  cases r with
  | zero =>
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by have := Nat.two_pow_pos (s*h+1); omega)
  | succ r =>
    have hp : 2^(min (s*h+1) (choices s (h+1) r v).log2) ≤ 2^(s*h+1) :=
      Nat.pow_le_pow_of_le (by decide) (Nat.min_le_left _ _)
    have hp' := Nat.two_pow_pos (min (s*h+1) (choices s (h+1) r v).log2)
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by omega)

/-- A path the original checker does not exclude. It includes exactly
the candidates visited by the original choices and refine operations. -/
inductive Path (row : Rows) (s : Nat) : Nat → List Nat → Nat → Prop where
  | done {p v} : Path row s 0 p v
  | step {r p v} (a : Nat) (live : (choices s p.length r v).testBit a = true)
      (tail : Path row s r (a::p) (advance row a p v)) :
        Path row s (r+1) p v

/-- No false return from the original walk is lost: the original bit
enumeration has sufficient fuel, hence it supplies a failed child. -/
theorem path_of_walk_false {row : Rows} {s r : Nat} {p : List Nat} {v : Nat}
    (bad : walk row s r p v = false) : Path row s r p v := by
  induction r generalizing p v with
  | zero => exact .done
  | succ r ih =>
    have hv : v ≠ 0 := by intro hz; simp [walk, hz] at bad
    rw [walk, if_neg (by simpa only [beq_iff_eq] using hv)] at bad
    let f := fun a => walk row s r (a::p) (advance row a p v)
    change bits f (s*p.length+1) (choices s p.length r v) = false at bad
    have next : ∃ a, (choices s p.length r v).testBit a = true ∧ f a = false := by
      apply Classical.byContradiction
      intro hn
      have all i (hi : (choices s p.length r v).testBit i = true) : f i = true := by
        cases hf : f i
        · exact (hn ⟨i, hi, hf⟩).elim
        · rfl
      have ht := bits_complete_of_lt f (choices_width s p.length r v) all
      rw [bad] at ht
      contradiction
    obtain ⟨a, hl, hb⟩ := next
    exact .step a hl (ih hb)

private theorem restrict_bit {f : Nat → Nat} {p : List Nat} {v b : Nat} :
    (restrict f p v).testBit b = true ↔
      v.testBit b = true ∧ ∀ i ∈ p, (f i).testBit b = true := by
  induction p generalizing v with
  | nil => simp [restrict]
  | cons j p ih =>
    rw [restrict, ih, Nat.testBit_and, Bool.and_eq_true]
    simp only [List.forall_mem_cons]
    exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩

private theorem refine_bit_subset {row : Rows} {p : List Nat} {v a b : Nat}
    (h : (refineTail row a p v).testBit b = true) : v.testBit b = true := by
  induction p generalizing v with
  | nil => exact h
  | cons j p ih =>
    rw [refineTail] at h
    exact (restrict_bit.mp (ih h)).1

private theorem refine_bit_pair {row : Rows} {p : List Nat} {v a b i j : Nat}
    (ord : p.Pairwise (· > ·))
    (h : (refineTail row a p v).testBit b = true)
    (hi : i ∈ p) (hj : j ∈ p) (hij : i < j) : ok row i j a b = true := by
  induction p generalizing v with
  | nil => simp at hi
  | cons z p ih =>
    obtain ⟨lt, rest⟩ := List.pairwise_cons.mp ord
    rw [refineTail] at h
    rcases List.mem_cons.mp hi with hie | hip
    · subst i
      rcases List.mem_cons.mp hj with hje | hjp
      · subst j
        omega
      · exact (Nat.lt_asymm hij (lt _ hjp)).elim
    · rcases List.mem_cons.mp hj with hje | hjp
      · subst z
        have hb := (restrict_bit.mp (refine_bit_subset h)).2 _ hip
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hb
        exact hb.2
      · exact ih rest h hip hjp

private theorem advance_bit_subset {row : Rows} {p : List Nat} {v a b : Nat}
    (h : (advance row a p v).testBit b = true) : v.testBit b = true ∧ a < b := by
  have hr : (refineTail row a p (v ^^^ (v &&& (2^(a+1)-1)))).testBit b = true := h
  have h' := refine_bit_subset hr
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one] at h'
  by_cases hab : b < a+1
  · simp [hab] at h'
  · exact ⟨by simpa [hab] using h', by omega⟩

private theorem path_tail {row : Rows} {s r : Nat} {p : List Nat} {v : Nat}
    (path : Path row s r p v) (ord : p.Pairwise (· > ·))
    (above : ∀ i ∈ p, ∀ a, v.testBit a = true → i < a) :
    ∃ t : List Nat, t.length = r ∧ t.Nodup ∧ (∀ a ∈ t, v.testBit a = true) ∧
      ∀ i ∈ p, ∀ j ∈ p, i < j → ∀ a ∈ t, ∀ b ∈ t, a < b →
        ok row i j a b = true := by
  induction path with
  | done =>
    exact ⟨[], rfl, List.nodup_nil, by simp, by simp⟩
  | @step r p v a hl tail ih =>
    have hav := choices_live hl
    have hp : (a::p).Pairwise (· > ·) :=
      List.pairwise_cons.mpr ⟨fun i hi => above i hi a hav, ord⟩
    have habove (i : Nat) (hi : i ∈ a::p) (b : Nat)
        (hb : (advance row a p v).testBit b = true) : i < b := by
      have hh := advance_bit_subset hb
      rcases List.mem_cons.mp hi with rfl | hi
      · exact hh.2
      · exact above i hi b hh.1
    obtain ⟨t, hc, hd, ht, hpair⟩ := ih hp habove
    have hnot : a ∉ t := by
      intro ha
      exact (Nat.lt_irrefl a) (advance_bit_subset (ht a ha)).2
    refine ⟨a::t, by rw [List.length_cons, hc], List.nodup_cons.mpr ⟨hnot, hd⟩, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with hba | hbt
      · subst b
        exact hav
      · exact (advance_bit_subset (ht b hbt)).1
    · intro i hi j hj hij b hb c hc' hbc
      rcases List.mem_cons.mp hb with hba | hbt
      · subst b
        rcases List.mem_cons.mp hc' with hca | hct
        · subst c
          omega
        · exact refine_bit_pair ord (ht c hct) hi hj hij
      · rcases List.mem_cons.mp hc' with hca | hct
        · subst c
          exact (Nat.lt_asymm hbc (advance_bit_subset (ht b hbt)).2).elim
        · exact hpair i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)
            hij b hbt c hct hbc

private theorem map_nodup_on {t : List Nat} (hd : t.Nodup) {label : Nat → Nat}
    (hi : ∀ a ∈ t, ∀ b ∈ t, label a = label b → a = b) : (t.map label).Nodup := by
  induction t with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    obtain ⟨hna, hdt⟩ := List.nodup_cons.mp hd
    exact List.nodup_cons.mpr
      ⟨fun h => by
        obtain ⟨b, hb, he⟩ := List.mem_map.mp h
        exact hna ((hi b (List.mem_cons_of_mem _ hb) a (by simp) he) ▸ hb),
      ih hdt (fun b hb c hc => hi b (List.mem_cons_of_mem _ hb) c (List.mem_cons_of_mem _ hc))⟩

private theorem color_excludes {row : Rows} {r : Nat} {p : List Nat}
    {v i j bins : Nat} {label : Nat → Nat} {t : List Nat}
    (good : colorPass row r p v i j bins label = true)
    (enough : r ≤ t.length) (distinct : t.Nodup) (live : ∀ a ∈ t, v.testBit a = true)
    (safe : ∀ i ∈ p, ∀ j ∈ p, i < j → ∀ a ∈ t, ∀ b ∈ t, a < b →
      ok row i j a b = true) : False := by
  unfold colorPass at good
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at good
  obtain ⟨⟨hi, hj, hij, hr⟩, checked⟩ := good
  have hv (a : Nat) (ha : a ∈ t) : a ∈ liveOffsets v := mem_liveOffsets.mpr (live a ha)
  have tested (a : Nat) (ha : a ∈ t) :=
    Bool.and_eq_true_iff.mp (checked a (hv a ha))
  have conflict (a b : Nat) (ha : a ∈ t) (hb : b ∈ t) (hab : a < b)
      (he : label a = label b) : False := by
    have ht := List.all_eq_true.mp (tested a ha).2 b (hv b hb)
    rw [if_pos ⟨hab, he⟩, safe i hi j hj hij a ha b hb hab] at ht
    contradiction
  have inject (a : Nat) (ha : a ∈ t) (b : Nat) (hb : b ∈ t)
      (he : label a = label b) : a = b := by
    rcases Nat.lt_trichotomy a b with ab | ab | ba
    · exact (conflict a b ha hb ab he).elim
    · exact ab
    · exact (conflict b a hb ha ba he.symm).elim
  have sub : t.map label ⊆ List.range bins := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (of_decide_eq_true (tested b hb).1)
  have hn := (map_nodup_on distinct inject).length_le_of_subset sub
  rw [List.length_map, List.length_range] at hn
  exact (Nat.not_le_of_gt hr) (Nat.le_trans enough hn)

/-- A replay can close only an empty family of surviving paths. In a
split, every live choice is checked by the original bits operator. -/
theorem noPath_of_pass {σ : Type} {row : Rows} {s fuel : Nat}
    {instructions : σ → Rule σ} {node : σ} {r : Nat} {p : List Nat} {v : Nat}
    (good : pass row s instructions fuel node r p v = true)
    (ord : p.Pairwise (· > ·))
    (above : ∀ i ∈ p, ∀ a, v.testBit a = true → i < a) :
    ¬ Path row s r p v := by
  induction fuel generalizing node r p v with
  | zero => simp [pass] at good
  | succ fuel ih =>
    intro path
    cases hnode : instructions node with
    | cap =>
      rw [pass, hnode, decide_eq_true_eq] at good
      obtain ⟨t, hc, hd, ht, _⟩ := path_tail path ord above
      have sub : t ⊆ liveOffsets v := fun a ha => mem_liveOffsets.mpr (ht a ha)
      have hcard := hd.length_le_of_subset sub
      rw [hc] at hcard
      exact (Nat.not_le_of_gt good) hcard
    | color i j bins label =>
      rw [pass, hnode] at good
      obtain ⟨t, hc, hd, ht, hpair⟩ := path_tail path ord above
      exact color_excludes good (Nat.le_of_eq hc.symm) hd ht hpair
    | split children =>
      rw [pass, hnode] at good
      cases path with
      | done => simp at good
      | @step r p v a ha tail =>
        have hchild : pass row s instructions fuel (children a) r (a::p)
            (advance row a p v) = true :=
          bits_ok (f := fun b => pass row s instructions fuel (children b) r (b::p)
            (advance row b p v)) ha good
        have ha' := choices_live ha
        have hp : (a::p).Pairwise (· > ·) :=
          List.pairwise_cons.mpr ⟨fun i hi => above i hi a ha', ord⟩
        have hb (i : Nat) (hi : i ∈ a::p) (b : Nat)
            (hb : (advance row a p v).testBit b = true) : i < b := by
          rcases List.mem_cons.mp hi with rfl | hi
          · exact (advance_bit_subset hb).2
          · exact above i hi b (advance_bit_subset hb).1
        exact ih hchild hp hb tail

/-- A successful compact replay proves the same Boolean statement as
the uncompressed reference walk, without reducing that walk. -/
theorem walk_of_pass {σ : Type} {row : Rows} {s fuel : Nat}
    {instructions : σ → Rule σ} {node : σ} {r : Nat} {p : List Nat} {v : Nat}
    (good : pass row s instructions fuel node r p v = true)
    (ord : p.Pairwise (· > ·))
    (above : ∀ i ∈ p, ∀ a, v.testBit a = true → i < a) :
    walk row s r p v = true := by
  cases h : walk row s r p v
  · exact (noPath_of_pass good ord above (path_of_walk_false h)).elim
  · rfl

theorem check_of_pass {σ : Type} {row : Rows} {s last fuel : Nat}
    {instructions : σ → Rule σ} {node : σ}
    (good : pass row s instructions fuel node last [0] (firstOffsetMask s last) = true) :
    check row s last = true := by
  apply walk_of_pass good (by simp)
  intro i hi a ha
  simp only [List.mem_singleton] at hi
  subst i
  unfold firstOffsetMask at ha
  rw [Nat.testBit_two_pow_sub_succ (x := 1) (Nat.one_lt_two_pow' _),
    Bool.and_eq_true] at ha
  have hn : a ≠ 0 := fun h => by subst a; simp at ha
  omega

theorem firstOffsetBranch_of_pass {σ : Type} {row : Rows} {s last i fuel : Nat}
    {instructions : σ → Rule σ} {node : σ} (hi : 0 < i) (hu : i ≤ s*last)
    (good : pass row s instructions fuel node (last-1) [i,0]
      (firstOffsetSuffix s last i) = true) :
    firstOffsetWalk row s last i = true := by
  apply walk_of_pass good (by simpa using hi)
  intro j hj a ha
  rw [firstOffsetSuffix_bit hu, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq] at ha
  have hj' : j = i ∨ j = 0 := by simpa using hj
  rcases hj' with rfl | rfl <;> omega


end StrongRudin.Search.Compact
#print axioms StrongRudin.Search.Compact.path_of_walk_false
#print axioms StrongRudin.Search.Compact.noPath_of_pass
#print axioms StrongRudin.Search.Compact.walk_of_pass
#print axioms StrongRudin.Search.Compact.check_of_pass
#print axioms StrongRudin.Search.Compact.firstOffsetBranch_of_pass
