import RootShards

namespace StrongRudin.Search.Compact

def stride101Shards : List (List Nat) :=
  [List.range' 1 20,List.range' 21 20,List.range' 41 20,
   List.range' 61 20,List.range' 81 21]

theorem stride101_exact : stride101Shards.flatten=List.range' 1 101 := by
  decide +kernel

theorem stride101_cover {r a : Nat}
    (live : (choices 101 1 r (2^(101*(r+1)+1)-2)).testBit a=true) :
    ∃ shard∈stride101Shards, a∈shard := by
  have lt : a<102 := by
    have nb := choices_bound 101 1 r (2^(101*(r+1)+1)-2)
    by_cases h : a<102
    · exact h
    ·
      have p : (2:Nat)^102≤2^a := Nat.pow_le_pow_right (by decide) (by omega)
      have q := Nat.ge_two_pow_of_testBit live
      omega
  have a0 : a≠0 := by
    intro e
    subst a
    have mask0 : (2^(101*(r+1)+1)-2 : Nat).testBit 0=false := by
      have pow : 1<2^(101*(r+1)+1) := by
        rw [Nat.pow_succ]
        have := Nat.two_pow_pos (101*(r+1))
        omega
      rw [Nat.testBit_two_pow_sub_succ pow]
      simp
    cases r <;> simp only [choices,Nat.testBit_and,mask0,Bool.false_and,Bool.false_eq_true] at live
  have u : a∈List.range' 1 101 := by
    apply List.mem_range'.mpr
    exact ⟨a-1, by omega, by omega⟩
  rw [←stride101_exact] at u
  exact List.mem_flatten.mp u

theorem tagged_stride101_of_five {cut : Tag} {row : Rows} {r : Nat}
    (passes : ∀ shard∈stride101Shards, rootShard cut row 101 r shard=true) :
    taggedWalk cut row 101 (r+1) [0] (2^(101*(r+1)+1)-2)=true :=
  tagged_root_of_shards (fun _ h => stride101_cover h) passes

#print axioms stride101_exact
#print axioms tagged_stride101_of_five
end StrongRudin.Search.Compact
