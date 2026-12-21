import StrongRudin.ThirdProjective

/-! The width needed by the uniform third-multiple exclusion is
automatic in each of the two windows used by Certificate.exclude.
The same four physical hits, not a second set of roots, are normalized. -/
namespace StrongRudin.ThirdShortModel

open ThirdEarlyRecords

namespace IntSource
variable {K : Nat}

private def four (i j k l : Fin K) (s : Fin 4) : Fin K :=
  if s.val=0 then i else if s.val=1 then j else if s.val=2 then k else l

private theorem four_bounds (D : IntSource K) (i j k l : Fin K)
    (ij : D.n i < D.n j) (jk : D.n j < D.n k) (kl : D.n k < D.n l)
    (s : Fin 4) : D.n i ≤ D.n (four i j k l s) ∧
      D.n (four i j k l s) ≤ D.n l := by
  unfold four
  split
  · omega
  · split
    · omega
    · split <;> omega

private theorem four_mem (i j k l : Fin K) (s : Fin 4) :
    four i j k l s ∈ [i,j,k,l] := by
  unfold four
  split
  · simp
  · split
    · simp
    · split <;> simp

/-- Comparing the positions after translation uses the original
integer step and never reselects a root. -/
theorem translated_width (D : IntSource K) (anchor : Nat)
    {i l : Fin K} {u t M : Nat}
    (left : D.n i = anchor+u) (right : D.n l = anchor+t)
    (limit : t ≤ M) : D.n l-D.n i ≤ M := by omega

private theorem at_most_51 (D : IntSource K)
    (h9 : 9 ≤ K) (h12 : K ≤ 12) (i : Fin K) : D.n i ≤ 51 := by
  have ht : ∀ k : Fin 13, 9 ≤ k.val → ThirdTailSpan.I (k.val-1) ≤ 51 := by
    decide +kernel
  have hl := Nat.le_trans D.limit (ht ⟨K, by omega⟩ h9)
  have hn := D.inside i
  omega

/-- Normalize a quartet within its own four-element list, then relabel
it back into the actual source. This preserves the endpoint as well
as the pivot, including for a reflected search key. -/
theorem same_roots_normalized (D : IntSource K) (i j k l : Fin K)
    (ij : D.n i < D.n j) (jk : D.n j < D.n k) (kl : D.n k < D.n l) :
    ∃ P : NormalizedAt D.n,
      (P.b,P.c,P.d) = Search.key (D.n j-D.n i) (D.n k-D.n i) (D.n l-D.n i) ∧
      (∀ s ∈ [P.pivot,P.slotB,P.slotC,P.endpoint],
        s ∈ [i,j,k,l] ∧ D.n i ≤ D.n s ∧ D.n s ≤ D.n l) ∧
      ((P.e=1 ∧ P.pivot=i) ∨ (P.e= -1 ∧ P.pivot=l)) := by
  let f := four i j k l
  let n := fun s : Fin 4 => D.n (f s)
  have hn0 : n 0 = D.n i := rfl
  have hn1 : n 1 = D.n j := rfl
  have hn2 : n 2 = D.n k := rfl
  have hn3 : n 3 = D.n l := rfl
  obtain ⟨A,key,ori⟩ := normalizedAt_of_four (pos := n) (0 : Fin 4) 1 2 3
    (by simpa only [hn0,hn1] using ij) (by simpa only [hn1,hn2] using jk)
    (by simpa only [hn2,hn3] using kl)
  let P : NormalizedAt D.n :=
    ⟨f A.pivot,f A.slotB,f A.slotC,f A.endpoint,A.b,A.c,A.d,A.g,A.e,
      A.shape,A.scale,A.sign,A.slotB_eq,A.slotC_eq,A.endpoint_eq⟩
  refine ⟨P,?_,?_,?_⟩
  · simpa only [P,hn0,hn1,hn2,hn3] using key
  · intro s hs
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with rfl|rfl|rfl|rfl <;>
      exact ⟨four_mem i j k l _,D.four_bounds i j k l ij jk kl _⟩
  · rcases ori with ⟨he,hh⟩|⟨he,hh⟩
    · exact Or.inl ⟨he, (congrArg f hh).trans rfl⟩
    · exact Or.inr ⟨he, (congrArg f hh).trans rfl⟩

/-- Certificates use radius 96 for the nine-hit window and 2020
for the twenty-one-hit window. In the first radius, the Short
bound strengthens 96 to 51 when K is at most twelve. -/
def CertificateWidth (K d : Nat) : Prop :=
  (K ≤ 21 ∧ d ≤ 12*8) ∨ (22 ≤ K ∧ d ≤ 101*20)

theorem physical_width_of_certificate (D : IntSource K) {i l : Fin K}
    (h9 : 9 ≤ K) (bounds : CertificateWidth K (D.n l-D.n i)) :
    D.n l-D.n i ≤ Data.width K := by
  unfold Data.width
  by_cases small : K ≤ 12
  · rw [if_pos small]
    exact Nat.le_trans (Nat.sub_le _ _) (D.at_most_51 h9 small l)
  · rw [if_neg small]
    rcases bounds with ⟨hk,hd⟩|⟨hk,hd⟩
    · rwa [if_pos hk]
    · rwa [if_neg (by omega : ¬ K≤21)]

/-- Only the single physical third-abscissa identification is in
scope. Its projective form has no denominator nonvanishing or
reduced-coordinate side condition. -/
def PhysicalThird (D : IntSource K) (P : NormalizedAt D.n) : Prop :=
  D.pivotSq P*(D.thirdPair P).1 = D.hitNumerator P*(D.thirdPair P).2

theorem exclude_third (D : IntSource K) (P : NormalizedAt D.n) (h9 : 9 ≤ K)
    (h248 : K ≤ 248) {i l : Fin K}
    (pivot : D.n i ≤ D.n P.pivot ∧ D.n P.pivot ≤ D.n l)
    (endpoint : D.n i ≤ D.n P.endpoint ∧ D.n P.endpoint ≤ D.n l)
    (bounds : CertificateWidth K (D.n l-D.n i))
    (third : D.PhysicalThird P) : False := by
  have hcap := D.physical_width_of_certificate h9 bounds
  have good : D.projectiveThirdFlag P = true := decide_eq_true third
  have bad := D.projectiveThirdFlag_false_in_window P h9 h248 (by omega) (by omega)
  rw [bad] at good
  exact Bool.noConfusion good

/-- Reconstruct the equality of cross-products from the exact
signed slope. This is the form supplied by Abscissa.ratio at m=3. -/
theorem physicalThird_of_homogeneous (D : IntSource K) (P : NormalizedAt D.n)
    (hom : let rhs := D.thirdPair P
      D.pivotSq P*(rhs.1-(P.b:Int)*P.c*rhs.2) =
        ((P.b:Int)*P.c*P.d)*rhs.2*(P.e*D.stepZ*P.g)) :
    D.PhysicalThird P := by
  have endSq :
    (D.x P.endpoint)^2 = D.pivotSq P+(P.e*D.stepZ*(P.g:Int))*(P.d:Int) := by
    rw [D.hit P.endpoint,P.endpoint_eq,pivotSq,D.hit P.pivot]
    grind
  unfold PhysicalThird hitNumerator
  rw [endSq]
  dsimp only at hom
  grind

/-- A certificate's window contains last+1 distinct actual roots.
This derives the 9≤K gate from late or early certificate data,
rather than adding a new Short assumption. -/
theorem window_card (D : IntSource K) {last : Nat}
    (label : Fin (last+1) → Fin K)
    (positions : ∀ i j : Fin (last+1), i.val<j.val → D.n (label i)<D.n (label j)) :
    last+1 ≤ K := by
  have ord (i j : Fin (last+1)) (lt : i.val<j.val) : (label i).val < (label j).val := by
    apply Nat.lt_of_not_ge
    intro h
    rcases Nat.eq_or_lt_of_le h with eq|cl
    · have e : label j = label i := Fin.ext eq
      have hi := positions i j lt
      rw [e] at hi
      omega
    · have hi := positions i j lt
      have hj := D.inc (label j) (label i) cl
      omega
  have lower (i : Nat) (hi : i ≤ last) : i ≤ (label ⟨i,by omega⟩).val := by
    induction i with
    | zero => omega
    | succ i ih =>
      have hi' : i ≤ last := by omega
      have strict := ord ⟨i,by omega⟩ ⟨i+1,by omega⟩ (Nat.lt_succ_self i)
      have prev := ih hi'
      change (label ⟨i,by omega⟩).val < (label ⟨i+1,by omega⟩).val at strict
      omega
  have atLast := lower last (Nat.le_refl _)
  have inside := (label ⟨last,by omega⟩).isLt
  omega

/-- The row callback can leave the 3T alternative open. It then
owes only a disjunction for the *same* oriented point and shape.
No claim is made about stored bits away from this input. -/
theorem guarded_row (D : IntSource K) (h9 : 9 ≤ K) (h248 : K ≤ 248)
    (i j k l : Fin K)
    (ij : D.n i < D.n j) (jk : D.n j < D.n k) (kl : D.n k < D.n l)
    (bounds : CertificateWidth K (D.n l-D.n i))
    {accept : Bool}
    (rest : ∀ P : NormalizedAt D.n,
      (P.b,P.c,P.d) = Search.key (D.n j-D.n i) (D.n k-D.n i) (D.n l-D.n i) →
      (∀ s ∈ [P.pivot,P.slotB,P.slotC,P.endpoint],
        s ∈ [i,j,k,l] ∧ D.n i ≤ D.n s ∧ D.n s ≤ D.n l) →
      ((P.e=1 ∧ P.pivot=i) ∨ (P.e= -1 ∧ P.pivot=l)) →
      accept = true ∨ D.PhysicalThird P) : accept = true := by
  obtain ⟨P,key,inFour,ori⟩ := D.same_roots_normalized i j k l ij jk kl
  rcases rest P key inFour ori with ok|third
  · exact ok
  have left := inFour P.pivot (by simp)
  have right := inFour P.endpoint (by simp)
  exact False.elim (D.exclude_third P h9 h248 left.2 right.2 bounds third)

end IntSource
end StrongRudin.ThirdShortModel

#print axioms StrongRudin.ThirdShortModel.IntSource.same_roots_normalized
#print axioms StrongRudin.ThirdShortModel.IntSource.physical_width_of_certificate
#print axioms StrongRudin.ThirdShortModel.IntSource.exclude_third
#print axioms StrongRudin.ThirdShortModel.IntSource.physicalThird_of_homogeneous
#print axioms StrongRudin.ThirdShortModel.IntSource.window_card
#print axioms StrongRudin.ThirdShortModel.IntSource.guarded_row
