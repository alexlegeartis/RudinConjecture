import Parent3ContainedShort
import TagPhysics

namespace StrongRudin.Search.Compact

def parent3Cut : Tag := fun p a => (a::p) == StrongRudin.Recorded3.parent.reverse

/-- The additional tag is allowed only under an explicit ambient stock.
`inside` ties every witnessed offset to the actual benchmark endpoints. -/
theorem avoids_parent3_of_short {A q t K : Nat} {n : Nat→Nat}
    (q0 : 0<q) (cap : q≤2^4000) (count : 15≤K)
    (order : ∀ i, i+1<K → n i<n (i+1))
    (roots : ∀ i<K, ∃ z : Nat,z*z=A+q*n i)
    (span : 8*n (K-1)≤8*n 0+3*(K*K))
    {p xs : List Nat}
    (sq : ∀ i∈p++xs, ∃ z : Nat,z*z=A+q*(t+i))
    (inside : ∀ i∈p++xs, n 0≤t+i ∧ t+i≤n (K-1)) :
    avoids parent3Cut p xs := by
  induction xs generalizing p with
  | nil => trivial
  | cons a xs ih =>
    have into (i : Nat) (h : i ∈ (a::p)++xs) : i∈p++(a::xs) := by
      simpa only [List.cons_append,List.mem_cons,List.mem_append,or_assoc,or_left_comm,or_comm] using h
    refine ⟨?_,ih (fun i hi => sq i (into i hi)) (fun i hi => inside i (into i hi))⟩
    cases h : parent3Cut p a with
    | false => rfl
    | true =>
      have eq : a::p=StrongRudin.Recorded3.parent.reverse := beq_iff_eq.mp h
      have inOrig (i : Nat) (hi : i∈StrongRudin.Recorded3.parent) : i∈p++(a::xs) :=
        into i (List.mem_append.mpr (.inl (eq.symm ▸ List.mem_reverse.mpr hi)))
      have isZero : 0∈StrongRudin.Recorded3.parent := by decide
      have isLast : 1197∈StrongRudin.Recorded3.parent := by decide
      have hfirst : n 0≤t := by simpa using (inside 0 (inOrig 0 isZero)).1
      have hlast : t+1197≤n (K-1) := (inside 1197 (inOrig 1197 isLast)).2
      exact False.elim (Parent3.no_contained_short_of_parent q0 cap count
        (fun i hi => sq i (inOrig i hi)) order roots hfirst hlast span)

def shortCuts : Tag := fun p a => currentCuts p a || parent3Cut p a

theorem no_short_replay_with_witness {row : Rows} {s r v A q t K : Nat}
    {n : Nat→Nat} {p xs : List Nat} (path : WitnessPath row s r p v xs)
    (q0 : 0<q) (cap : q≤2^4000) (count : 15≤K)
    (order : ∀ i, i+1<K → n i<n (i+1))
    (roots : ∀ i<K, ∃ z : Nat,z*z=A+q*n i)
    (span : 8*n (K-1)≤8*n 0+3*(K*K))
    (sq : ∀ i∈p++xs, ∃ z : Nat,z*z=A+q*(t+i))
    (inside : ∀ i∈p++xs, n 0≤t+i ∧ t+i≤n (K-1)) :
    taggedWalk shortCuts row s r p v = false := by
  have localSq (i : Nat) (hi : i∈p++xs) : ∃ z : Nat,z*z=(A+q*t)+q*i := by
    simpa only [Nat.mul_add,Nat.add_assoc] using sq i hi
  exact (path.to_tagged (avoids_or (avoids_cuts_of_hits q0 cap localSq)
    (avoids_parent3_of_short q0 cap count order roots span sq inside))).no_success

#print axioms avoids_parent3_of_short
#print axioms no_short_replay_with_witness
end StrongRudin.Search.Compact
