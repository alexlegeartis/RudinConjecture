import Lean

namespace StrongRudin.ThreeAgree

private theorem partition_length {α : Type} (f : α→Bool) (v : List α) :
    (v.filter f).length+(v.filter fun x => !f x).length=v.length := by
  induction v with
  | nil => rfl
  | cons a v ih =>
    by_cases h : f a=true <;> simp_all <;> omega

/-- More than two rows per binary sign pattern force three increasing
positions with identical signs on all selected columns. -/
theorem three_aligned (s : Nat→Nat→Bool) (p xs : List Nat)
    (ord : xs.Pairwise (·<·)) (count : 2^p.length*2 < xs.length) :
    ∃ i∈xs, ∃ j∈xs, ∃ k∈xs, i<j ∧ j<k ∧
      ∀ c∈p, s c i=s c j ∧ s c j=s c k := by
  induction p generalizing xs with
  | nil =>
    have H : 2<xs.length := by simpa using count
    have h0 : 0<xs.length := by omega
    have h1 : 1<xs.length := by omega
    refine ⟨xs[0],List.getElem_mem h0,xs[1],List.getElem_mem h1,xs[2],List.getElem_mem H,
      List.pairwise_iff_getElem.mp ord _ _ h0 h1 (by decide),
      List.pairwise_iff_getElem.mp ord _ _ h1 H (by decide),?_⟩
    simp
  | cons c p ih =>
    let f := s c
    let ys := xs.filter f
    let zs := xs.filter (fun x=> !f x)
    let cap := 2^p.length*2
    have add : ys.length+zs.length=xs.length := partition_length f xs
    have tot : 2*cap<xs.length := by
      rw [List.length_cons,Nat.pow_succ] at count
      simpa only [cap,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using count
    by_cases H : cap<ys.length
    · obtain ⟨i,hi,j,hj,k,hk,l1,l2,sg⟩ := ih ys (ord.filter _) H
      have f0 := List.mem_filter.mp hi
      have f1 := List.mem_filter.mp hj
      have f2 := List.mem_filter.mp hk
      refine ⟨i,f0.1,j,f1.1,k,f2.1,l1,l2,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with e|e
      · subst v
        exact ⟨f0.2.trans f1.2.symm,f1.2.trans f2.2.symm⟩
      · exact sg v e
    · have hz : cap<zs.length := by omega
      obtain ⟨i,hi,j,hj,k,hk,l1,l2,sg⟩ := ih zs (ord.filter _) hz
      have f0 := List.mem_filter.mp hi
      have f1 := List.mem_filter.mp hj
      have f2 := List.mem_filter.mp hk
      refine ⟨i,f0.1,j,f1.1,k,f2.1,l1,l2,?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with e|e
      · subst v
        have a : f i=false := by simpa using f0.2
        have b : f j=false := by simpa using f1.2
        have c : f k=false := by simpa using f2.2
        exact ⟨a.trans b.symm,b.trans c.symm⟩
      · exact sg v e

end StrongRudin.ThreeAgree

#print axioms StrongRudin.ThreeAgree.three_aligned
