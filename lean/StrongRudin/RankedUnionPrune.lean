import StrongRudin.SparseRowReplay

/-! An early-rank obstruction using varying old pairs. A leaf names
only one old pair per same-color pair of early offsets. -/
namespace StrongRudin.Search.Compact.RankedUnion

/-- A raw translated quartet bit of the reference table. -/
def readQuartet (row : Rows) (i j a b : Nat) : Bool :=
  (row (j-i) (a-i)).testBit (b-i)

/-- The first k future hits all precede this bound. -/
def earlyCap (s : Nat) (p : List Nat) (k : Nat) : Nat :=
  s*(p.length+k-1)

def earlyOffsets (s : Nat) (p : List Nat) (v k : Nat) : List Nat :=
  (liveOffsets v).filter (fun a => decide (a ≤ earlyCap s p k))

/-- A certified obstruction reads precisely one old-pair row bit for
each equal-color increasing pair in the early subset. -/
def witnessBlocks (row : Rows) (p : List Nat) (a b : Nat) (w : Nat × Nat) : Bool :=
  decide (w.1 ∈ p ∧ w.2 ∈ p ∧ w.1 < w.2) &&
    !(readQuartet row w.1 w.2 a b)

def earlyColorPass (row : Rows) (s r : Nat) (p : List Nat) (v k bins : Nat)
    (label : Nat → Nat) (witness : Nat → Nat → Nat × Nat) : Bool :=
  let e := earlyOffsets s p v k
  decide (k ≤ r ∧ bins < k) &&
    e.all (fun a => decide (label a < bins) && e.all (fun b =>
      if a < b ∧ label a = label b then witnessBlocks row p a b (witness a b)
      else true))

private theorem restrict_live {f : Nat → Nat} {p : List Nat} {v b : Nat}
    (h : (restrict f p v).testBit b = true) :
    v.testBit b = true ∧ ∀ i ∈ p, (f i).testBit b = true := by
  induction p generalizing v with
  | nil => exact ⟨h, by simp⟩
  | cons i p ih =>
    rw [restrict] at h
    obtain ⟨hb, hs⟩ := ih h
    rw [Nat.testBit_and, Bool.and_eq_true] at hb
    refine ⟨hb.1, ?_⟩
    intro j hj
    rcases List.mem_cons.mp hj with e | hj'
    · subst j
      exact hb.2
    · exact hs j hj'

private theorem refine_live {row : Rows} {p : List Nat} {v a b : Nat}
    (h : (refineTail row a p v).testBit b = true) : v.testBit b = true := by
  induction p generalizing v with
  | nil => exact h
  | cons j p ih =>
    rw [refineTail] at h
    exact (restrict_live (ih h)).1

private theorem refine_pair {row : Rows} {p : List Nat} {v a b i j : Nat}
    (ord : p.Pairwise (· > ·)) (h : (refineTail row a p v).testBit b = true)
    (hi : i ∈ p) (hj : j ∈ p) (hij : i < j) : readQuartet row i j a b = true := by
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
        have hb := (restrict_live (refine_live h)).2 _ hip
        rw [Nat.testBit_shiftLeft, Bool.and_eq_true] at hb
        exact hb.2
      · exact ih rest h hip hjp

private theorem choice_rank {s h r v a : Nat}
    (alive : (choices s h r v).testBit a = true) :
    v.testBit a = true ∧ a ≤ s*h := by
  cases r with
  | zero =>
    simp only [choices, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq] at alive
    exact ⟨alive.1, Nat.le_of_lt_succ alive.2⟩
  | succ r =>
    simp only [choices, Nat.testBit_and, Bool.and_eq_true, Nat.testBit_two_pow_sub_one,
      decide_eq_true_eq] at alive
    exact ⟨alive.1, Nat.le_of_lt_succ (Nat.lt_of_lt_of_le alive.2 (Nat.min_le_left _ _))⟩

/-- A surviving path supplies k distinct early labels, compatible for
every old pair, even though only the references used by the leaf are read. -/
theorem Path.early_tail {row : Rows} {s r : Nat} {p : List Nat} {v k : Nat}
    (path : Path row s r p v) (count : k ≤ r)
    (ord : p.Pairwise (· > ·)) (ahead : Ahead p v) :
    ∃ t : List Nat, t.length = k ∧ t.Nodup ∧
      (∀ a ∈ t, v.testBit a = true ∧ a ≤ earlyCap s p k) ∧
      ∀ i ∈ p, ∀ j ∈ p, i < j → ∀ a ∈ t, ∀ b ∈ t, a < b →
        readQuartet row i j a b = true := by
  induction path generalizing k with
  | done =>
    have he : k = 0 := by omega
    subst k
    exact ⟨[], rfl, List.nodup_nil, by simp, by simp⟩
  | @step r p v a ha path ih =>
    cases k with
    | zero => exact ⟨[], rfl, List.nodup_nil, by simp, by simp⟩
    | succ k =>
      obtain ⟨hav, hrank⟩ := choice_rank ha
      have hord : (a::p).Pairwise (· > ·) :=
        List.pairwise_cons.mpr ⟨fun i hi => ahead i hi a hav, ord⟩
      have had : Ahead (a::p) (advance row a p v) := by
        intro i hi b hb
        obtain ⟨hl, hlt⟩ := advance_live_from_old hb
        rcases List.mem_cons.mp hi with he | hi'
        · subst i
          exact hlt
        · exact ahead i hi' b hl
      obtain ⟨t, hlen, hnd, hmem, hpairs⟩ := ih (k := k) (by omega) hord had
      have notA : a ∉ t := by
        intro ht
        exact (Nat.lt_irrefl a) (advance_live_from_old (hmem a ht).1).2
      have capEq : earlyCap s (a::p) k = earlyCap s p (k+1) := by
        unfold earlyCap
        simp only [List.length_cons]
        congr 1
        omega
      refine ⟨a::t, by rw [List.length_cons,hlen],
        List.nodup_cons.mpr ⟨notA,hnd⟩, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with e | hb'
        · subst b
          refine ⟨hav, Nat.le_trans hrank ?_⟩
          exact Nat.mul_le_mul_left s (by omega)
        · have h := hmem b hb'
          exact ⟨(advance_live_from_old h.1).1, capEq ▸ h.2⟩
      · intro i hi j hj hij b hb c hc hbc
        rcases List.mem_cons.mp hb with hba | hbt
        · subst b
          rcases List.mem_cons.mp hc with hca | hct
          · subst c
            omega
          · exact refine_pair ord (hmem c hct).1 hi hj hij
        · rcases List.mem_cons.mp hc with hca | hct
          · subst c
            exact (Nat.lt_asymm hbc (advance_live_from_old (hmem b hbt).1).2).elim
          · exact hpairs i (List.mem_cons_of_mem _ hi) j (List.mem_cons_of_mem _ hj)
              hij b hbt c hct hbc

private theorem nodup_map_of {t : List Nat} (hd : t.Nodup) {label : Nat → Nat}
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

/-- Every compatible, duplicate-free subset of the early labels
uses at most the declared number of colors of a valid obstruction. -/
theorem compatible_subset_length_le {row : Rows} {s r : Nat} {p : List Nat} {v k bins : Nat}
    {label : Nat → Nat} {witness : Nat → Nat → Nat × Nat}
    (good : earlyColorPass row s r p v k bins label witness = true)
    {t : List Nat} (hnd : t.Nodup) (early : t ⊆ earlyOffsets s p v k)
    (hpairs : ∀ i ∈ p, ∀ j ∈ p, i < j → ∀ a ∈ t, ∀ b ∈ t, a < b →
      readQuartet row i j a b = true) : t.length ≤ bins := by
  unfold earlyColorPass at good
  rw [Bool.and_eq_true, List.all_eq_true] at good
  have tested := good.2
  have checked (a : Nat) (ha : a ∈ t) := Bool.and_eq_true_iff.mp (tested a (early ha))
  have conflict (a b : Nat) (ha : a ∈ t) (hb : b ∈ t) (hab : a < b)
      (eq : label a = label b) : False := by
    have hw := List.all_eq_true.mp (checked a ha).2 b (early hb)
    rw [if_pos ⟨hab,eq⟩] at hw
    unfold witnessBlocks at hw
    rw [Bool.and_eq_true, decide_eq_true_eq] at hw
    let w := witness a b
    have safe := hpairs w.1 hw.1.1 w.2 hw.1.2.1 hw.1.2.2 a ha b hb hab
    rw [safe] at hw
    exact Bool.noConfusion hw.2
  have inject (a : Nat) (ha : a ∈ t) (b : Nat) (hb : b ∈ t)
      (he : label a = label b) : a = b := by
    rcases Nat.lt_trichotomy a b with ab | ab | ba
    · exact (conflict a b ha hb ab he).elim
    · exact ab
    · exact (conflict b a hb ha ba he.symm).elim
  have sub : t.map label ⊆ List.range bins := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    exact List.mem_range.mpr (of_decide_eq_true (checked b hb).1)
  have h := (nodup_map_of hnd inject).length_le_of_subset sub
  simpa only [List.length_map, List.length_range] using h

/-- The exact uncompressed walk accepts whenever an early color
obstruction is checked. Witness old pairs may differ at every edge. -/
theorem walk_of_earlyColorPass {row : Rows} {s r : Nat} {p : List Nat} {v k bins : Nat}
    {label : Nat → Nat} {witness : Nat → Nat → Nat × Nat}
    (good : earlyColorPass row s r p v k bins label witness = true)
    (ord : p.Pairwise (· > ·)) (ahead : Ahead p v) :
    walk row s r p v = true := by
  cases bad : walk row s r p v
  · have good' := good
    unfold earlyColorPass at good
    obtain ⟨count, few⟩ := of_decide_eq_true (Bool.and_eq_true_iff.mp good).1
    obtain ⟨t, hlen, hnd, hmem, hpairs⟩ :=
      Path.early_tail (path_of_walk_false bad) count ord ahead
    have early (a : Nat) (ha : a ∈ t) : a ∈ earlyOffsets s p v k :=
      List.mem_filter.mpr ⟨mem_liveOffsets.mpr (hmem a ha).1, decide_eq_true (hmem a ha).2⟩
    have h := compatible_subset_length_le good' hnd (fun a ha => early a ha) hpairs
    rw [hlen] at h
    exact (Nat.not_le_of_gt few h).elim
  · rfl

namespace Demo

/-- A reached three-offset prefix; the edge test on its earliest two
future slots uses both (0,1) and (0,2). Late offsets have no such cuts. -/
def row : Rows := fun b c =>
  if 3 ≤ c ∧ c ≤ 7 ∧ ((b = 1 ∧ c % 2 = 1) ∨ (b = 2 ∧ c % 2 = 0))
  then 2^13-2^9 else 2^13-1

def old : List Nat := [2,1,0]
def start : Nat := 2^13-2
def tail : Nat := advance row 2 [1,0] (advance row 1 [0] start)
def pairFor (a _ : Nat) : Nat × Nat := if a % 2 = 0 then (0,2) else (0,1)

theorem prefix_reached :
    (choices 2 1 5 start).testBit 1 = true ∧
      (choices 2 2 4 (advance row 1 [0] start)).testBit 2 = true ∧
      tail = 2^13-2^3 := by decide +kernel

theorem early_closed : walk row 2 4 old tail = true := by
  apply walk_of_earlyColorPass (k := 2) (bins := 1) (label := fun _ => 0)
    (witness := pairFor)
  · decide +kernel
  · decide +kernel
  · intro i hi b hb
    have hi' : i=2 ∨ i=1 ∨ i=0 := by simpa [old] using hi
    have hb' := (advance_live_from_old hb).2
    rcases hi' with rfl | rfl | rfl <;> omega

/-- A simple tail cap doesn't close, and no fixed old pair blocks
every early pair. The late block also survives all old-pair queries. -/
theorem comparisons :
    (liveOffsets tail).length = 10 ∧ (choices 2 3 3 tail).testBit 3 = true ∧
      readQuartet row 0 1 4 5 = true ∧ readQuartet row 0 2 3 4 = true ∧
      readQuartet row 1 2 3 4 = true := by decide +kernel

def late : List Nat := [9,10,11,12]

private theorem late_mem_early : late ⊆ earlyOffsets 2 old tail 4 := by
  have h : late.all (fun a => decide (a ∈ earlyOffsets 2 old tail 4)) = true := by
    decide +kernel
  exact fun a ha => of_decide_eq_true (List.all_eq_true.mp h a ha)

private theorem late_compatible :
    ∀ i ∈ old, ∀ j ∈ old, i < j → ∀ a ∈ late, ∀ b ∈ late, a < b →
      readQuartet row i j a b = true := by
  have h : old.all (fun i => old.all (fun j => if i < j then
      late.all (fun a => late.all (fun b => if a < b then readQuartet row i j a b
        else true)) else true)) = true := by decide +kernel
  intro i hi j hj hij a ha b hb hab
  have h₁ := List.all_eq_true.mp (List.all_eq_true.mp h i hi) j hj
  rw [if_pos hij] at h₁
  have h₂ := List.all_eq_true.mp (List.all_eq_true.mp h₁ a ha) b hb
  rwa [if_pos hab] at h₂

/-- Even the union over every old pair cannot color the entire
remaining tail with fewer than four colors. The rank cutoff is essential. -/
theorem whole_tail_rejects_all_colorings (bins : Nat) (label : Nat → Nat)
    (witness : Nat → Nat → Nat × Nat) :
    earlyColorPass row 2 4 old tail 4 bins label witness = false := by
  apply Bool.eq_false_iff.mpr
  intro good
  have ndup : late.Nodup := by decide +kernel
  have lower := compatible_subset_length_le good ndup late_mem_early late_compatible
  have h : 4 ≤ bins := lower
  have upper : bins < 4 :=
    (of_decide_eq_true (Bool.and_eq_true_iff.mp good).1).2
  omega

end Demo
end StrongRudin.Search.Compact.RankedUnion

#print axioms StrongRudin.Search.Compact.RankedUnion.Path.early_tail
#print axioms StrongRudin.Search.Compact.RankedUnion.compatible_subset_length_le
#print axioms StrongRudin.Search.Compact.RankedUnion.walk_of_earlyColorPass
#print axioms StrongRudin.Search.Compact.RankedUnion.Demo.prefix_reached
#print axioms StrongRudin.Search.Compact.RankedUnion.Demo.early_closed
#print axioms StrongRudin.Search.Compact.RankedUnion.Demo.comparisons
#print axioms StrongRudin.Search.Compact.RankedUnion.Demo.whole_tail_rejects_all_colorings
