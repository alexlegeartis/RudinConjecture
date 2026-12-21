import Parent3ShortTag
import AlignedPhaseApply
import WitnessIngress

namespace StrongRudin.Search.Compact
open StrongRudin.MultiPhase

def alignedCut : Tag := fun p a =>
  archivedCluster.any (fun sw => (a::p)==(sw.2.take 18).reverse)

def allShortCuts : Tag := fun p a => shortCuts p a || alignedCut p a

theorem avoids_aligned_of_short {A q t K : Nat} {n : Nat→Nat}
    (q0 : 0<q) (cap : q≤2^4000) (count : 18≤K)
    (order : ∀ i, i+1<K → n i<n (i+1))
    (roots : ∀ i<K, ∃ z : Nat,z*z=A+q*n i)
    (span : 8*n (K-1)≤8*n 0+3*(K*K))
    {p xs : List Nat}
    (sq : ∀ i∈p++xs, ∃ z : Nat,z*z=A+q*(t+i)) :
    avoids alignedCut p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons a xs ih =>
    have into (i : Nat) (h : i ∈ (a::p)++xs) : i∈p++(a::xs) := by
      simpa only [List.cons_append,List.mem_cons,List.mem_append,or_assoc,or_left_comm,or_comm] using h
    refine ⟨?_,ih (fun i hi => sq i (into i hi))⟩
    cases h : alignedCut p a with
    | false => rfl
    | true =>
      obtain ⟨⟨s,w⟩,mem,eq⟩ := List.any_eq_true.mp h
      have eq' : a::p=(w.take 18).reverse := beq_iff_eq.mp eq
      refine False.elim (no_short_of_translated_cluster (t:=t) q0 cap count mem ?_ order roots span)
      intro i hi
      exact sq i (into i (List.mem_append.mpr (.inl (eq'.symm ▸ List.mem_reverse.mpr hi))))

theorem no_combined_short_replay {row : Rows} {s r v A q t K : Nat}
    {n : Nat→Nat} {p xs : List Nat} (path : WitnessPath row s r p v xs)
    (q0 : 0<q) (cap : q≤2^4000) (count : 18≤K)
    (order : ∀ i, i+1<K → n i<n (i+1))
    (roots : ∀ i<K, ∃ z : Nat,z*z=A+q*n i)
    (span : 8*n (K-1)≤8*n 0+3*(K*K))
    (sq : ∀ i∈p++xs, ∃ z : Nat,z*z=A+q*(t+i))
    (inside : ∀ i∈p++xs, n 0≤t+i ∧ t+i≤n (K-1)) :
    taggedWalk allShortCuts row s r p v=false := by
  have localSq (i : Nat) (hi : i∈p++xs) : ∃ z : Nat,z*z=(A+q*t)+q*i := by
    simpa only [Nat.mul_add,Nat.add_assoc] using sq i hi
  have hp := avoids_parent3_of_short q0 cap (by omega : 15≤K) order roots span sq inside
  exact (path.to_tagged (avoids_or
    (avoids_or (avoids_cuts_of_hits q0 cap localSq) hp)
    (avoids_aligned_of_short q0 cap count order roots span sq))).no_success

def allShortCheck (row : Rows) (s last : Nat) : Bool :=
  taggedWalk allShortCuts row s last [0] (2^(s*last+1)-2)

theorem allShortCheck_sound {row : Rows} {x n : Nat→Nat} {s last A q t K : Nat}
    (zero : x 0=0) (inc : ∀ i j, i<j → j≤last → x i<x j)
    (bd : ∀ i≤last, x i≤s*i)
    (safe : ∀ i j k l, i<j → j<k → k<l → l≤last → WitnessIngress.ok row (x i) (x j) (x k) (x l)=true)
    (q0 : 0<q) (cap : q≤2^4000) (count : 18≤K)
    (order : ∀ i, i+1<K → n i<n (i+1))
    (roots : ∀ i<K, ∃ z : Nat,z*z=A+q*n i)
    (span : 8*n (K-1)≤8*n 0+3*(K*K))
    (hit : ∀ i≤last, ∃ z : Nat,z*z=A+q*(t+x i))
    (contained : ∀ i≤last, n 0≤t+x i ∧ t+x i≤n (K-1))
    (pass : allShortCheck row s last=true) : False := by
  let xs := (List.range' 1 last).map x
  have path : WitnessPath row s last [0] (2^(s*last+1)-2) xs := by
    apply WitnessIngress.witness_complete inc bd safe
    · simp [Nat.add_comm]
    · simp
    · intro a ha
      simp only [List.mem_singleton] at ha
      exact ⟨0, by decide, zero.trans ha.symm⟩
    · intro i lo hi
      have pos := inc 0 i lo hi
      have lt := Nat.lt_succ_of_le (Nat.le_trans (bd i hi) (Nat.mul_le_mul_left s hi))
      have h : 1<2^(s*last+1) := by
        rw [Nat.pow_succ]
        have := Nat.two_pow_pos (s*last)
        omega
      rw [Nat.testBit_two_pow_sub_succ h]
      simp only [decide_eq_true lt,Bool.true_and,Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr (fun hx =>
        (show x i≠0 by omega) (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hx))
  have member (j : Nat) (h : j∈[0]++xs) : ∃ i≤last, x i=j := by
    rcases List.mem_append.mp h with h|h
    · have e := List.mem_singleton.mp h
      exact ⟨0, by omega, zero.trans e.symm⟩
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
      obtain ⟨u,hu,he⟩ := List.mem_range'.mp hi
      exact ⟨i, by omega, rfl⟩
  have sq (j : Nat) (h : j∈[0]++xs) : ∃ z : Nat,z*z=A+q*(t+j) := by
    obtain ⟨i,hi,rfl⟩ := member j h
    exact hit i hi
  have within (j : Nat) (h : j∈[0]++xs) : n 0≤t+j ∧ t+j≤n (K-1) := by
    obtain ⟨i,hi,rfl⟩ := member j h
    exact contained i hi
  have contra := no_combined_short_replay path q0 cap count order roots span sq within
  exact Bool.noConfusion (pass.symm.trans contra)

#print axioms avoids_aligned_of_short
#print axioms no_combined_short_replay
#print axioms allShortCheck_sound
end StrongRudin.Search.Compact
