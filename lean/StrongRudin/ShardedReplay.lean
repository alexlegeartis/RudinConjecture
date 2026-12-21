import StrongRudin.SparseRowReplay

/-! Disjoint first-offset certificate shards. The import manifest rejects
missing and repeated offsets; each shard is checked against the same
production row table only at its declared normalized cuts. -/
namespace StrongRudin.Search.Compact.Sharded

/-- Rows are reconstructed from this shard's cuts, never taken from an
independently supplied table. Instruction node names are local. -/
structure Shard where
  offset : Nat
  cuts : List Shape
  fuel : Nat
  root : Nat
  instructions : Nat → Rule Nat

def atOffset (shards : List Shard) (i : Nat) : List Shard :=
  shards.filter (fun a => decide (a.offset = i))

/-- Reject out-of-range shards, then require exactly one occurrence of
every offset in 1..stride. Repeated records are rejected, not deduped. -/
def rosterOK (s : Nat) (shards : List Shard) : Bool :=
  shards.all (fun a => decide (1 ≤ a.offset ∧ a.offset ≤ s)) &&
    (List.range s).all (fun n => decide ((atOffset shards (n+1)).length = 1))

theorem roster_atOffset {s i : Nat} {shards : List Shard}
    (good : rosterOK s shards = true) (i₀ : 1 ≤ i) (is : i ≤ s) :
    ∃ a : Shard, atOffset shards i = [a] ∧ a ∈ shards ∧ a.offset = i := by
  unfold rosterOK at good
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 (i-1)
    (List.mem_range.mpr (by omega : i-1 < s))
  have h' := of_decide_eq_true h
  rw [show i-1+1=i by omega] at h'
  obtain ⟨a, ha⟩ := List.length_eq_one_iff.mp h'
  have ha' : a ∈ atOffset shards i := by rw [ha]; simp
  obtain ⟨hs, hi⟩ := List.mem_filter.mp ha'
  exact ⟨a, ha, hs, of_decide_eq_true hi⟩

theorem roster_rejects_missing {s i : Nat} {shards : List Shard}
    (i₀ : 1 ≤ i) (is : i ≤ s)
    (missing : ∀ a ∈ shards, a.offset ≠ i) : rosterOK s shards = false := by
  apply Bool.eq_false_iff.mpr
  intro good
  obtain ⟨a, _, hs, hi⟩ := roster_atOffset good i₀ is
  exact missing a hs hi

theorem roster_rejects_conflict {s i : Nat} {shards : List Shard}
    (i₀ : 1 ≤ i) (is : i ≤ s)
    (duplicate : 2 ≤ (atOffset shards i).length) : rosterOK s shards = false := by
  apply Bool.eq_false_iff.mpr
  intro good
  obtain ⟨_, h, _, _⟩ := roster_atOffset good i₀ is
  rw [h] at duplicate
  contradiction

/-- The start state is computed here, not received in a shard. -/
def startMask (s last : Nat) : Nat := 2^(s*last+1)-2

/-- The single old prefix label zero causes no quartet reads during the
first step. Thus this exact continuation mask is row-independent. -/
def shardMask (s last i : Nat) : Nat :=
  advance (fun _ _ => 0) i [0] (startMask s last)

def snippetPass (prod : Rows) (s last : Nat) (a : Shard) : Bool :=
  verifyCutSnippets prod a.cuts (s*last)

def tracePass (s last : Nat) (a : Shard) : Bool :=
  let row := rowsFromKeys (keepExcept a.cuts) (s*last)
  pass row s a.instructions a.fuel a.root (last-1) [a.offset,0] (shardMask s last a.offset)

def shardPass (prod : Rows) (s last : Nat) (a : Shard) : Bool :=
  snippetPass prod s last a && tracePass s last a

def batchPass (prod : Rows) (s last : Nat) (shards : List Shard) : Bool :=
  rosterOK s shards && shards.all (shardPass prod s last)

/-- Independently serialized first-offset replays can use the literal
suffix used by FirstOffsetSearch. -/
theorem shardMask_eq_suffix {s last i : Nat} (hi : i ≤ s*last) :
    shardMask s last i = 2^(s*last+1)-2^(i+1) := by
  change (startMask s last ^^^ (startMask s last &&& (2^(i+1)-1))) = _
  have cap : 2^(i+1) ≤ 2^(s*last+1) := Nat.pow_le_pow_of_le (by decide) (by omega)
  have hpos := Nat.two_pow_pos (i+1)
  apply Nat.eq_of_testBit_eq
  intro b
  rw [Nat.testBit_xor, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      show 2^(s*last+1)-2^(i+1) = 2^(s*last+1)-((2^(i+1)-1)+1) by omega,
      Nat.testBit_two_pow_sub_succ (by omega), Nat.testBit_two_pow_sub_one]
  by_cases hb : b < i+1
  · simp [hb]
  · unfold startMask
    rw [Nat.testBit_two_pow_sub_succ (x := 1) (Nat.one_lt_two_pow' _)]
    have oneFalse : (1 : Nat).testBit b = false := Bool.eq_false_iff.mpr
      (fun ht => by have := Nat.testBit_one_eq_true_iff_self_eq_zero.mp ht; omega)
    simp [hb, oneFalse]

private theorem start_label {s last b : Nat}
    (h : (startMask s last).testBit b = true) : 0 < b ∧ b ≤ s*last := by
  unfold startMask at h
  rw [Nat.testBit_two_pow_sub_succ (x := 1) (Nat.one_lt_two_pow' _),
    Bool.and_eq_true, decide_eq_true_eq] at h
  have hn : b ≠ 0 := fun hb => by subst b; simp at h
  exact ⟨by omega, by omega⟩

private theorem shardState {s last i : Nat} (hi : 1 ≤ i) (hit : i ≤ s*last) :
    StateWindow 0 (s*last) [i,0] (shardMask s last i) ∧
      [i,0].Pairwise (· > ·) ∧ Ahead [i,0] (shardMask s last i) := by
  have tail (n : Nat) (h : (shardMask s last i).testBit n = true) :
      (startMask s last).testBit n = true ∧ i < n := advance_live_from_old h
  refine ⟨⟨?_, fun n hn => ⟨Nat.zero_le _, (start_label (tail n hn).1).2⟩⟩, ?_, ?_⟩
  · intro b hb
    have hb' : b=i ∨ b=0 := by simpa using hb
    rcases hb' with rfl | rfl
    · exact ⟨Nat.zero_le _, hit⟩
    · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · simpa using (show 0 < i by omega)
  · intro b hb n hn
    have hb' : b=i ∨ b=0 := by simpa using hb
    have lt := (tail n hn).2
    rcases hb' with rfl | rfl <;> omega

/-- Check only this shard's production cut snippets, then replay its
private conservative trace. The result refers to the exact common prod. -/
theorem walk_of_shard_pass {prod : Rows} {s last : Nat} {a : Shard}
    (good : shardPass prod s last a = true)
    (hi : 1 ≤ a.offset) (hit : a.offset ≤ s*last) :
    walk prod s (last-1) [a.offset,0] (shardMask s last a.offset) = true := by
  obtain ⟨win, ord, ahead⟩ := shardState hi hit
  have hgood := Bool.and_eq_true_iff.mp good
  have cut : verifyCutSnippets prod a.cuts (s*last-0) = true := hgood.1
  have replay := walk_of_pass hgood.2 ord ahead
  exact walk_success_of_verified_cutSnippets (Nat.le_refl (s*last))
    cut win ord ahead (MaskSub.refl _) replay

private theorem root_choice {s last r i : Nat}
    (h : (choices s 1 r (startMask s last)).testBit i = true) :
    1 ≤ i ∧ i ≤ s := by
  cases r with
  | zero =>
    simp only [choices, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq, Nat.mul_one] at h
    exact ⟨(start_label h.1).1, Nat.le_of_lt_succ h.2⟩
  | succ r =>
    simp only [choices, Nat.testBit_and, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq, Nat.mul_one] at h
    exact ⟨(start_label h.1).1,
      Nat.le_of_lt_succ (Nat.lt_of_lt_of_le h.2 (Nat.min_le_left _ _))⟩

/-- This theorem assembles independently checked shard proofs. It does
not evaluate either the original monolithic traversal or one combined
sparse table. Handoff uses manifest coverage plus a theorem per shard. -/
theorem check_of_shard_passes {prod : Rows} {s last : Nat} {shards : List Shard}
    (last₀ : 0 < last) (roster : rosterOK s shards = true)
    (passed : ∀ a ∈ shards, shardPass prod s last a = true) :
    check prod s last = true := by
  cases last with
  | zero => omega
  | succ r =>
    change walk prod s (r+1) [0] (startMask s (r+1)) = true
    apply walk_success_of_all_children
    intro i live
    have il : 1 ≤ i ∧ i ≤ s := root_choice live
    obtain ⟨a, _, hamem, ha⟩ := roster_atOffset roster il.1 il.2
    have lower : 1 ≤ a.offset := by rw [ha]; exact il.1
    have upper : a.offset ≤ s*(r+1) := by
      rw [ha]
      exact Nat.le_trans il.2 (Nat.le_mul_of_pos_right s (Nat.succ_pos r))
    have h := walk_of_shard_pass (passed a hamem) lower upper
    rw [ha] at h
    exact h

theorem check_of_batch_pass {prod : Rows} {s last : Nat} {shards : List Shard}
    (last₀ : 0 < last) (good : batchPass prod s last shards = true) :
    check prod s last = true :=
  check_of_shard_passes last₀ (Bool.and_eq_true_iff.mp good).1
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2)

/-- Exact 21-hit ingress. The roster covers offsets 1..101,
and the prefix already contains two hits of the required 21. -/
theorem check21_of_101_shard_passes {prod : Rows} {shards : List Shard}
    (roster : rosterOK 101 shards = true)
    (passed : ∀ a ∈ shards, shardPass prod 101 20 a = true) :
    check prod 101 20 = true :=
  check_of_shard_passes (by decide) roster passed

namespace Demo

def demoProduction : Rows := fun _ _ => 0

def localCuts (i : Nat) : List Shape :=
  (List.range 7).flatMap fun a =>
    (List.range 7).filterMap fun b =>
      if i < a ∧ a < b then some (key i a b) else none

def demoShard (i : Nat) : Shard where
  offset := i
  cuts := localCuts i
  fuel := 2
  root := 0
  instructions := fun n => if n = 0 then .split (fun _ => 1) else .cap

theorem first_pass : shardPass demoProduction 2 3 (demoShard 1) = true := by
  decide +kernel

theorem second_pass : shardPass demoProduction 2 3 (demoShard 2) = true := by
  decide +kernel

theorem two_shards : check demoProduction 2 3 = true := by
  apply check_of_shard_passes (shards := [demoShard 1, demoShard 2]) (by decide)
  · decide +kernel
  · intro a ha
    have ha' : a = demoShard 1 ∨ a = demoShard 2 := by simpa using ha
    rcases ha' with rfl | rfl
    · exact first_pass
    · exact second_pass

theorem distinct_cut_sets :
    (1,2,5) ∈ (demoShard 1).cuts ∧ (1,2,5) ∉ (demoShard 2).cuts := by
  decide +kernel

theorem missing_shard_rejected : batchPass demoProduction 2 3 [demoShard 1] = false := by
  decide +kernel

theorem conflicting_shard_rejected :
    batchPass demoProduction 2 3
      [demoShard 1, { demoShard 2 with offset := 1 }, demoShard 2] = false := by
  decide +kernel

end Demo
end StrongRudin.Search.Compact.Sharded

#print axioms StrongRudin.Search.Compact.Sharded.shardMask_eq_suffix
#print axioms StrongRudin.Search.Compact.Sharded.roster_atOffset
#print axioms StrongRudin.Search.Compact.Sharded.roster_rejects_missing
#print axioms StrongRudin.Search.Compact.Sharded.roster_rejects_conflict
#print axioms StrongRudin.Search.Compact.Sharded.walk_of_shard_pass
#print axioms StrongRudin.Search.Compact.Sharded.check_of_shard_passes
#print axioms StrongRudin.Search.Compact.Sharded.check21_of_101_shard_passes
#print axioms StrongRudin.Search.Compact.Sharded.Demo.two_shards
#print axioms StrongRudin.Search.Compact.Sharded.Demo.distinct_cut_sets
#print axioms StrongRudin.Search.Compact.Sharded.Demo.missing_shard_rejected
#print axioms StrongRudin.Search.Compact.Sharded.Demo.conflicting_shard_rejected
