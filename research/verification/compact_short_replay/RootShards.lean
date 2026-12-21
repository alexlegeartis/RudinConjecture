import TaggedReplay

namespace StrongRudin.Search.Compact

private theorem clear_top_bound {v k : Nat} (hv : v≠0) (h : v.log2≤k) :
    (v ^^^ (2^v.log2))<2^k := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  by_cases eq : v.log2=i
  · rw [Nat.testBit_xor,←eq,Nat.testBit_log2 hv,Nat.testBit_two_pow_self]
    rfl
  · have hlt : v.log2<i := by omega
    rw [Nat.testBit_xor,Nat.testBit_lt_two_pow ((Nat.log2_lt hv).mp hlt),
      Nat.testBit_two_pow_of_ne eq]
    rfl

private theorem clear_top_subset {v i : Nat} (hv : v≠0)
    (hb : (v ^^^ (2^v.log2)).testBit i=true) : v.testBit i=true := by
  by_cases e : v.log2=i
  · exact e ▸ Nat.testBit_log2 hv
  · simpa [Nat.testBit_xor,Nat.testBit_two_pow_of_ne e] using hb

/-- Completeness of the finite bit fold with enough fuel. -/
theorem bits_true_of_each {f : Nat→Bool} {n v : Nat} (bound : v<2^n)
    (checks : ∀ i, v.testBit i=true → f i=true) : bits f n v=true := by
  induction n generalizing v with
  | zero =>
    have e : v=0 := by simp only [Nat.pow_zero] at bound; omega
    simp [e,bits]
  | succ n ih =>
    by_cases z : v=0
    · simp [z,bits]
    · simp only [bits,beq_iff_eq,z,↓reduceIte,Bool.and_eq_true]
      exact ⟨checks _ (Nat.testBit_log2 z),ih
        (clear_top_bound z (Nat.lt_succ_iff.mp ((Nat.log2_lt z).mpr bound)))
        (fun i h => checks i (clear_top_subset z h))⟩

theorem choices_bound (s h r v : Nat) : choices s h r v<2^(s*h+1) := by
  cases r with
  | zero =>
    unfold choices
    have hx := Nat.and_le_right (n:=v) (m:=2^(s*h+1)-1)
    have pos := Nat.two_pow_pos (s*h+1)
    omega
  | succ r =>
    unfold choices
    let m := min (s*h+1) (choices s (h+1) r v).log2
    have hl : m≤s*h+1 := Nat.min_le_left _ _
    have pow : 2^m≤2^(s*h+1) := Nat.pow_le_pow_right (by decide) hl
    have hx := Nat.and_le_right (n:=v) (m:=2^m-1)
    have pos := Nat.two_pow_pos m
    change v &&& (2^m-1) < _
    omega

/-- Assemble independently certified child checks into a single check
without using an external count of visited nodes. -/
theorem tagged_assemble_children {cut : Tag} {row : Rows} {s r v : Nat} {p : List Nat}
    (checkChild : ∀ a, (choices s p.length r v).testBit a=true →
      (cut p a || taggedWalk cut row s r (a::p) (advance row a p v))=true) :
    taggedWalk cut row s (r+1) p v=true := by
  by_cases z : v=0
  · simp [z,taggedWalk]
  · simp only [taggedWalk,beq_iff_eq,z,↓reduceIte]
    exact bits_true_of_each (choices_bound _ _ _ _) checkChild

def rootShard (cut : Tag) (row : Rows) (s r : Nat) (shard : List Nat) : Bool :=
  let v := 2^(s*(r+1)+1)-2
  let live := choices s 1 r v
  shard.all (fun a => !(live.testBit a) ||
    (cut [0] a || taggedWalk cut row s r [a,0] (advance row a [0] v)))

theorem tagged_root_of_shards {cut : Tag} {row : Rows} {s r : Nat} {shards : List (List Nat)}
    (cover : ∀ a, (choices s 1 r (2^(s*(r+1)+1)-2)).testBit a=true →
      ∃ shard∈shards, a∈shard)
    (passes : ∀ shard∈shards, rootShard cut row s r shard=true) :
    taggedWalk cut row s (r+1) [0] (2^(s*(r+1)+1)-2)=true := by
  apply tagged_assemble_children
  intro a live
  have live' : (choices s 1 r (2^(s*(r+1)+1)-2)).testBit a=true := live
  obtain ⟨shard,hs,ha⟩ := cover a live'
  have sub := passes shard hs
  unfold rootShard at sub
  have hit := List.all_eq_true.mp sub a ha
  simp only [live',Bool.not_true,Bool.false_or] at hit
  exact hit

#print axioms bits_true_of_each
#print axioms tagged_assemble_children
#print axioms tagged_root_of_shards
end StrongRudin.Search.Compact
