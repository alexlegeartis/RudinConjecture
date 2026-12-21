import StrongRudin.FixedPivotOddGlobalBaseIngress

namespace StrongRudin.FixedPivot.OddLeafRamification
open ActualCompletion FontaineBridge StrongRudin.Archimedean OddHandoff
open scoped NumberField StrongRudin.FixedPivot.ActualCompletion IntermediateField
noncomputable section

section Physical

variable {F : Type*} [Field F] {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

/-- The original four column radicals in identity physical order, with
the greatest hit as pivot. No new square-root choices are made. -/
def physicalPivotRadical (D : Lifts F n x) (i : Fin 4) : F :=
  D.z (Equiv.refl (Fin 5)) i

/-- The ordinary integer distances are strictly positive and strictly
decreasing in physical order, with the largest position fixed. -/
theorem physicalPivotDistances (hn : StrictMono n) :
    (∀ i, 0 < OddSum.pivotDistance n i) ∧ StrictAnti (OddSum.pivotDistance n) := by
  have lt4 (i : Fin 4) : n i.castSucc < n 4 := hn (Fin.castSucc_lt_last i)
  refine ⟨fun i => Nat.sub_pos_of_lt (lt4 i),?_⟩
  intro i j hij
  have h : n i.castSucc < n j.castSucc := hn (show i.castSucc < j.castSucc from hij)
  have h4 := lt4 j
  unfold OddSum.pivotDistance
  omega

theorem physicalPivotRadical_sq (D : Lifts F n x) (hn : StrictMono n) (i : Fin 4) :
    (physicalPivotRadical D i)^2 = (OddSum.pivotDistance n i:F) := by
  have lo : n i.castSucc ≤ n 4 := hn.monotone (Fin.castSucc_lt_last i).le
  unfold physicalPivotRadical OddSum.pivotDistance
  rw [D.z_sq,Nat.cast_sub lo]
  rfl

/-- At an arbitrary allowed permutation, the four printed radicands
are precisely the same physical distances in the induced order. -/
theorem labelledPivotRadical_sq (D : Lifts F n x) (hn : StrictMono n)
    (σ : Pivot) (i : Fin 4) :
    (D.z σ.val i)^2 = (OddSum.pivotDistance n (permSlot σ i):F) := by
  have lo : n (permSlot σ i).castSucc ≤ n 4 :=
    hn.monotone (Fin.castSucc_lt_last (permSlot σ i)).le
  have hslot : σ.val (labelSlot i) = (permSlot σ i).castSucc :=
    (labelSlot_permSlot σ i).symm
  rw [D.z_sq,σ.property,hslot,OddSum.pivotDistance,Nat.cast_sub lo]

theorem labelledPivotRadical_eq_or_eq_neg (D : Lifts F n x) (σ : Pivot) (i : Fin 4) :
    D.z σ.val i = physicalPivotRadical D (permSlot σ i) ∨
      D.z σ.val i = -physicalPivotRadical D (permSlot σ i) := by
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  unfold physicalPivotRadical
  rw [D.z_sq,D.z_sq,σ.property,labelSlot_permSlot]
  rfl

variable [CharZero F]

/-- A single field containing the four identity-ordered radicals
already contains both initial projective coordinates at every label. -/
theorem initialPairAt_mem_of_physical_radicals (D : Lifts F n x) (K : IntermediateField ℚ F)
    (hK : ∀ i, physicalPivotRadical D i ∈ K) (u : PivotChoice) :
    (initialPairAt D u).1 ∈ K ∧ (initialPairAt D u).2 ∈ K := by
  have hz (i : Fin 4) : D.z u.1.val i ∈ K := by
    rcases labelledPivotRadical_eq_or_eq_neg D u.1 i with h|h
    · exact h ▸ hK _
    · rw [h]
      exact K.neg_mem (hK _)
  let y (i : Fin 4) : F :=
    if u.2 i then (x (u.1.val (labelSlot i)):F) else -(x (u.1.val (labelSlot i)):F)
  have hy (i : Fin 4) : y i ∈ K := by
    unfold y
    split
    · exact K.intCast_mem _
    · exact K.neg_mem (K.intCast_mem _)
  let M (i j : Fin 4) := y i * D.z u.1.val j - y j * D.z u.1.val i
  have hM (i j : Fin 4) : M i j ∈ K :=
    K.sub_mem (K.mul_mem (hy i) (hz j)) (K.mul_mem (hy j) (hz i))
  change M 0 1*M 2 3∈K ∧ M 0 2*M 1 3∈K
  exact ⟨K.mul_mem (hM 0 1) (hM 2 3),K.mul_mem (hM 0 2) (hM 1 3)⟩

theorem initialProjectiveRatio_mem_of_physical_radicals
    (D : Lifts F n x) (K : IntermediateField ℚ F)
    (hK : ∀ i, physicalPivotRadical D i ∈ K) (u : PivotChoice) :
    projectiveRatio (initialPairAt D u) ∈ K := by
  have h := initialPairAt_mem_of_physical_radicals D K hK u
  exact K.div_mem h.1 h.2

end Physical

section Budget

/-- No order contribution changes when the original four distances
are read in the order of the signed columns. -/
theorem permutedPivotOrderBudget (n : Fin 5 → ℕ) (p : ℕ) (σ : Pivot) :
    (∑ i : Fin 4, (OddSum.pivotDistance n (permSlot σ i)).factorization p) =
      OddSum.pivotVP n p := by
  classical
  let e : Equiv.Perm (Fin 4) :=
    Equiv.ofBijective (permSlot σ)
      ⟨permSlot_injective σ,Finite.surjective_of_injective (permSlot_injective σ)⟩
  exact Fintype.sum_equiv e _ _ (fun _ => rfl)

/-- Exact tiny-budget dichotomy for the four physical or permuted
factorization orders. In budget one a unique slot has order one. -/
theorem pivot_low_order_budget (n : Fin 5 → ℕ) (p : ℕ) (σ : Pivot)
    (hlow : OddSum.pivotVP n p ≤ 1) :
    let a (i : Fin 4) := (OddSum.pivotDistance n (permSlot σ i)).factorization p
    (OddSum.pivotVP n p = 0 ∧ ∀ i, a i = 0) ∨
    (OddSum.pivotVP n p = 1 ∧ ∃ i, a i = 1 ∧ ∀ j, j ≠ i → a j = 0) := by
  let a (i : Fin 4) := (OddSum.pivotDistance n (permSlot σ i)).factorization p
  have budget : ∑ i : Fin 4, a i = OddSum.pivotVP n p :=
    permutedPivotOrderBudget n p σ
  have le (i : Fin 4) : a i ≤ OddSum.pivotVP n p := by
    rw [← budget]
    exact Finset.single_le_sum (f:=a) (fun j _ => Nat.zero_le (a j)) (Finset.mem_univ i)
  by_cases h : ∀ i, a i = 0
  · left
    exact ⟨by rw [← budget]; simp [h],h⟩
  · obtain ⟨i,hi⟩ := not_forall.mp h
    have hi1 : a i = 1 := by have := le i; omega
    have hp1 : OddSum.pivotVP n p = 1 := by have := le i; omega
    right
    refine ⟨hp1,i,hi1,?_⟩
    intro j hj
    have eq := Finset.sum_erase_add (s:=Finset.univ) a (Finset.mem_univ i)
    rw [budget,hi1,hp1] at eq
    have le' : a j ≤ ∑ k ∈ (Finset.univ : Finset (Fin 4)).erase i, a k :=
      Finset.single_le_sum (f:=a) (fun k _ => Nat.zero_le (a k))
        (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩)
    have sum0 : (∑ k ∈ (Finset.univ : Finset (Fin 4)).erase i, a k) = 0 := by omega
    exact Nat.eq_zero_of_le_zero (le'.trans_eq sum0)

end Budget

section Ingress
variable {F : Type*} [Field F] [NumberField F]
local instance physicalOddPrime (v : NumberField.FinitePlace F) : Fact (prime v).Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

/-- The outstanding global algebraic input has exactly one field and
the four physical radicals, not separate fields for each permutation. -/
def FourPhysicalRadicalIndexLaw {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (D : Lifts F n x) (v : NumberField.FinitePlace F) : Prop :=
  ∃ K : IntermediateField ℚ F,
    letI : NumberField K := NumberField.of_intermediateField K
    let e := NumberFieldWeights.e (restrictedPlace (K:=K) v)
    (∀ i, physicalPivotRadical D i ∈ K) ∧ ¬prime v∣e ∧
      (OddSum.pivotVP n (prime v) ≤ 1 → e = OddSum.pivotVP n (prime v)+1)

theorem globalBaseLaw_of_fourPhysicalRadicals {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (D : Lifts F n x) (v : NumberField.FinitePlace F)
    (base : FourPhysicalRadicalIndexLaw D v) : GlobalBaseLaw D v := by
  obtain ⟨K,mem,tame,small⟩ := base
  intro u
  exact ⟨K,initialProjectiveRatio_mem_of_physical_radicals D K mem u,tame,small⟩

end Ingress
end
end StrongRudin.FixedPivot.OddLeafRamification

#print axioms StrongRudin.FixedPivot.OddLeafRamification.physicalPivotDistances
#print axioms StrongRudin.FixedPivot.OddLeafRamification.physicalPivotRadical_sq
#print axioms StrongRudin.FixedPivot.OddLeafRamification.labelledPivotRadical_sq
#print axioms StrongRudin.FixedPivot.OddLeafRamification.labelledPivotRadical_eq_or_eq_neg
#print axioms StrongRudin.FixedPivot.OddLeafRamification.initialProjectiveRatio_mem_of_physical_radicals
#print axioms StrongRudin.FixedPivot.OddLeafRamification.permutedPivotOrderBudget
#print axioms StrongRudin.FixedPivot.OddLeafRamification.pivot_low_order_budget
#print axioms StrongRudin.FixedPivot.OddLeafRamification.globalBaseLaw_of_fourPhysicalRadicals
