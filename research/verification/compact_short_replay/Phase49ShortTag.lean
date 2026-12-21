import AlignedShortTag
import Phase49ApplyCompat

namespace StrongRudin.Search.Compact
open StrongRudin.MultiPhase

/-- Recognize inclusion, not equality with an archive row: extra hits
cannot hide the common phase-49 core. -/
def phase49CoreCut : Tag := fun p a =>
  [0,1,2].any (fun sh => phase49Core.all (fun i => (a::p).contains (sh+i)))

theorem phase49Cut_hits_archives :
    phase49Archive.all (fun w =>
      let p := (w.take 17).reverse
      phase49CoreCut p.tail p.head!) = true := by decide +kernel

theorem avoids_phase49_of_short {A q t K : Nat} {n : Nat→Nat}
    (q0 : 0<q) (cap : q≤2^4000) (count : 10≤K)
    (order : ∀ i, i+1<K → n i<n (i+1))
    (roots : ∀ i<K, ∃ z : Nat,z*z=A+q*n i)
    (span : 8*n (K-1)≤8*n 0+3*(K*K))
    {p xs : List Nat}
    (sq : ∀ i∈p++xs, ∃ z : Nat,z*z=A+q*(t+i)) :
    avoids phase49CoreCut p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons a xs ih =>
    have into (i : Nat) (h : i ∈ (a::p)++xs) : i∈p++(a::xs) := by
      simpa only [List.cons_append,List.mem_cons,List.mem_append,or_assoc,or_left_comm,or_comm] using h
    refine ⟨?_,ih (fun i hi => sq i (into i hi))⟩
    cases h : phase49CoreCut p a with
    | false => rfl
    | true =>
      obtain ⟨sh,_,checked⟩ := List.any_eq_true.mp h
      refine False.elim (no_short_of_phase49_core (s:=t+sh) q0 cap count ?_ order roots span)
      intro i hi
      have mem : sh+i∈a::p := List.contains_iff_mem.mp (List.all_eq_true.mp checked i hi)
      simpa only [Nat.add_assoc] using sq (sh+i) (into _ (List.mem_append.mpr (.inl mem)))

def phaseExtendedShortCuts : Tag := fun p a => allShortCuts p a || phase49CoreCut p a

theorem no_phase_extended_short_replay {row : Rows} {s r v A q t K : Nat}
    {n : Nat→Nat} {p xs : List Nat} (path : WitnessPath row s r p v xs)
    (q0 : 0<q) (cap : q≤2^4000) (count : 18≤K)
    (order : ∀ i, i+1<K → n i<n (i+1))
    (roots : ∀ i<K, ∃ z : Nat,z*z=A+q*n i)
    (span : 8*n (K-1)≤8*n 0+3*(K*K))
    (sq : ∀ i∈p++xs, ∃ z : Nat,z*z=A+q*(t+i))
    (inside : ∀ i∈p++xs, n 0≤t+i ∧ t+i≤n (K-1)) :
    taggedWalk phaseExtendedShortCuts row s r p v=false := by
  have localSq (i : Nat) (hi : i∈p++xs) : ∃ z : Nat,z*z=(A+q*t)+q*i := by
    simpa only [Nat.mul_add,Nat.add_assoc] using sq i hi
  have hp := avoids_parent3_of_short q0 cap (by omega : 15≤K) order roots span sq inside
  exact (path.to_tagged (avoids_or (avoids_or (avoids_or (avoids_cuts_of_hits q0 cap localSq) hp)
    (avoids_aligned_of_short q0 cap count order roots span sq))
    (avoids_phase49_of_short q0 cap (by omega : 10≤K) order roots span sq))).no_success

#print axioms phase49Cut_hits_archives
#print axioms avoids_phase49_of_short
#print axioms no_phase_extended_short_replay
end StrongRudin.Search.Compact
