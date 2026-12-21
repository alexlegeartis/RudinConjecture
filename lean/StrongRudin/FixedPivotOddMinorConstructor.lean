import StrongRudin.FixedPivotOddActual
import StrongRudin.FixedPivotOddPairFlip
import StrongRudin.FixedPivotOddGaugedWidth

namespace StrongRudin.FixedPivot.OddHandoff
open StrongRudin.Archimedean WithZero RealOrder

/-- Under strict Chart A every normalized unit has residue equal to
one of the two signs of the same actual first unit. -/
theorem near_first_of_strict_chart {F : Type*} [Field F]
    (V : Valuation F ℤᵐ⁰) (y : Fin 4 → F) (h2 : (2:F) ≠ 0)
    (hv2 : rawExponent V (2:F) = 0)
    (hu : ∀ i, y i ≠ 0 ∧ rawExponent V (y i) = 0)
    (hq : ∀ i ≠ 0, y i-y 0 ≠ 0 ∧ y i+y 0 ≠ 0 ∧
      0 < rawExponent V ((y i)^2-(y 0)^2)) :
    ∀ i, Near V (y i) (y 0) ∨ Near V (y i) (-(y 0)) := by
  intro i
  by_cases h : i=0
  · subst i
    left
    unfold Near
    simp
  · obtain ⟨hm,hp,hv⟩ := hq i h
    have H := signed_pair_exact (rawExponent V) (rawExponent_mul V)
      (rawExponent_add V) (rawExponent_neg V) h2 hv2
      (hu i).1 (hu 0).1 (hu i).2 (hu 0).2 hm hp rfl hv
    rcases H with H | H
    · exact Or.inl ((near_iff_positive V hm).mpr H.1)
    · apply Or.inr
      unfold Near
      rw [sub_neg_eq_add]
      have HH := (near_iff_positive V (a:=y i) (b:=-(y 0)) (by simpa using hp)).mpr
        (by simpa using H.1)
      simpa [Near] using HH

noncomputable def physicalSlots (σ : Pivot) : Fin 4 ≃ Fin 4 :=
  Equiv.ofBijective (permSlot σ) ⟨permSlot_injective σ,
    Finite.surjective_of_injective (permSlot_injective σ)⟩

def originalPairLo (i : Fin 6) : Fin 4 := ⟨(pairLo i).val,by revert i; decide +kernel⟩
def originalPairHi (i : Fin 6) : Fin 4 := ⟨(pairHi i).val,by revert i; decide +kernel⟩

theorem originalPair_distinct (i : Fin 6) : originalPairLo i ≠ originalPairHi i := by
  revert i
  decide +kernel

noncomputable def physicalPairLo (σ : Pivot) (i : Fin 6) : Fin 4 :=
  (physicalSlots σ).symm (originalPairLo i)

noncomputable def physicalPairHi (σ : Pivot) (i : Fin 6) : Fin 4 :=
  (physicalSlots σ).symm (originalPairHi i)

theorem physicalPair_distinct (σ : Pivot) (i : Fin 6) :
    physicalPairLo σ i ≠ physicalPairHi σ i :=
  fun h => originalPair_distinct i ((physicalSlots σ).symm.injective h)

theorem physicalPair_index_exact (σ : Pivot) (i : Fin 6) :
    σ.val (labelSlot (physicalPairLo σ i)) = pairLo i ∧
    σ.val (labelSlot (physicalPairHi σ i)) = pairHi i := by
  have h₁ : permSlot σ (physicalPairLo σ i) = originalPairLo i :=
    (physicalSlots σ).apply_symm_apply _
  have h₂ : permSlot σ (physicalPairHi σ i) = originalPairHi i :=
    (physicalSlots σ).apply_symm_apply _
  constructor
  · rw [← labelSlot_permSlot,h₁]
    rfl
  · rw [← labelSlot_permSlot,h₂]
    rfl

/-- The gap used by a physical pair is exactly the canonical collision
coordinate in OddPlaceTable (not a differently permuted collision). -/
theorem physicalPair_collision {n : Fin 5 → ℕ} (hn : StrictMono n) (p : ℕ)
    (σ : Pivot) (i : Fin 6) :
    gapVal n p σ (physicalPairLo σ i) (physicalPairHi σ i) =
      (actualCollision n p i:ℝ) := by
  obtain ⟨hl,hh⟩ := physicalPair_index_exact σ i
  have ho : ∀ k : Fin 6, pairLo k < pairHi k := by decide +kernel
  unfold gapVal actualCollision natDist
  rw [hl,hh,show (n (pairLo i):ℤ)-(n (pairHi i):ℤ) =
      -((n (pairHi i):ℤ)-(n (pairLo i):ℤ)) by ring,
    Int.natAbs_neg,← Int.natCast_sub (hn (ho i)).le]
  simp

theorem signedUnit_not {F : Type*} [Field F] (x : F) (s : Bool) :
    signedUnit x (!s) = -(signedUnit x s) := by cases s <;> simp [signedUnit]

/-- Flipping the transported endpoint really exchanges the two signed
raw orders of the physical edge, irrespective of its orientation. -/
theorem physical_order_flip {F : Type*} [Field F]
    (V : Valuation F ℤᵐ⁰) (x z : Fin 4 → F) (σ : Pivot) (k : Fin 6)
    (s : Signs) :
    let i := physicalPairLo σ k
    let j := physicalPairHi σ k
    let t := OddCharge.flip i s
    rawExponent V (signedUnit (x i) (t i)*z j-signedUnit (x j) (t j)*z i) =
      rawExponent V (signedUnit (x i) (s i)*z j+signedUnit (x j) (s j)*z i) := by
  dsimp only
  let i := physicalPairLo σ k
  let j := physicalPairHi σ k
  have hn : j ≠ i := (physicalPair_distinct σ k).symm
  change rawExponent V (signedUnit (x i) (OddCharge.flip i s i)*z j-
      signedUnit (x j) (OddCharge.flip i s j)*z i) = _
  simp only [OddCharge.flip,Function.update_self,Function.update_of_ne hn,signedUnit_not]
  rw [show -(signedUnit (x i) (s i))*z j-signedUnit (x j) (s j)*z i =
      -(signedUnit (x i) (s i)*z j+signedUnit (x j) (s j)*z i) by ring, rawExponent_neg]

/-- Relative same-residue bits also switch on the same physical edge. -/
theorem physical_gauge_flip {F : Type*} [Field F]
    (V : Valuation F ℤᵐ⁰) (y : Fin 4 → F) (c : F) (σ : Pivot) (k : Fin 6)
    (s : Signs) :
    let i := physicalPairLo σ k
    let j := physicalPairHi σ k
    let t := OddCharge.flip i s
    (gaugeEquiv V y c t i = gaugeEquiv V y c t j) ↔
      (gaugeEquiv V y c s i ≠ gaugeEquiv V y c s j) := by
  classical
  dsimp only
  let i := physicalPairLo σ k
  let j := physicalPairHi σ k
  have hn : j ≠ i := (physicalPair_distinct σ k).symm
  change ((if Near V (y i) c then OddCharge.flip i s i else !(OddCharge.flip i s i)) =
    (if Near V (y j) c then OddCharge.flip i s j else !(OddCharge.flip i s j))) ↔
    ((if Near V (y i) c then s i else !(s i)) ≠ (if Near V (y j) c then s j else !(s j)))
  simp only [OddCharge.flip,Function.update_self,Function.update_of_ne hn]
  by_cases hi : Near V (y i) c <;> by_cases hj : Near V (y j) c <;>
    cases s i <;> cases s j <;> simp [hi,hj]

/-- The six physical transported edges cover all unordered pairs. -/
theorem physicalPair_cover (σ : Pivot) (i j : Fin 4) (hne : i ≠ j) :
    ∃ k : Fin 6, (physicalPairLo σ k = i ∧ physicalPairHi σ k = j) ∨
      (physicalPairLo σ k = j ∧ physicalPairHi σ k = i) := by
  have fin : ∀ a b : Fin 4, a ≠ b →
      ∃ k : Fin 6, (originalPairLo k=a ∧ originalPairHi k=b) ∨
        (originalPairLo k=b ∧ originalPairHi k=a) := by decide +kernel
  obtain ⟨k,h⟩ := fin (physicalSlots σ i) (physicalSlots σ j)
    (fun e => hne ((physicalSlots σ).injective e))
  refine ⟨k,?_⟩
  unfold physicalPairLo physicalPairHi
  rcases h with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨by rw [h₁,Equiv.symm_apply_apply],by rw [h₂,Equiv.symm_apply_apply]⟩
  · exact Or.inr ⟨by rw [h₁,Equiv.symm_apply_apply],by rw [h₂,Equiv.symm_apply_apply]⟩

/-- Zero sum of the canonical remainders implies the clean baseline
on every actual physical pair, not just on canonical indices. -/
theorem clean_physical_pairs (σ : Pivot) (u : ℕ) (order : Fin 4 → Fin 4 → ℕ)
    (sym : ∀ i j, order i j=order j i) (bit : Fin 4 → Bool)
    (base : ∀ i j, i ≠ j → (if bit i=bit j then 2*u else 0) ≤ order i j)
    (clean : (∑ k : Fin 6, signRemainder u (order (physicalPairLo σ k) (physicalPairHi σ k))
      (decide (bit (physicalPairLo σ k)=bit (physicalPairHi σ k)))) = 0) :
    ∀ i j, i ≠ j → order i j = if bit i=bit j then 2*u else 0 := by
  have hbase (k : Fin 6) :
      (if decide (bit (physicalPairLo σ k)=bit (physicalPairHi σ k)) then 2*u else 0) ≤
        order (physicalPairLo σ k) (physicalPairHi σ k) := by
    simpa only [decide_eq_true_eq] using base _ _ (physicalPair_distinct σ k)
  have h := clean_edges _ _ hbase clean
  intro i j hne
  obtain ⟨k,hk⟩ := physicalPair_cover σ i j hne
  have hk' := h k
  simp only [decide_eq_true_eq] at hk'
  rcases hk with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · simpa only [h₁,h₂] using hk'
  · rw [h₁,h₂,sym j i] at hk'
    by_cases he : bit i=bit j
    · simpa only [if_pos he,if_pos he.symm] using hk'
    · have hh : ¬bit j=bit i := fun h => he h.symm
      simpa only [if_neg he,if_neg hh] using hk'

/-- Width is a natural range once the six actual minor orders are
natural; no extra integrality premise on the third marked value. -/
theorem actualWidth_from_integral_pairs {F : Type*} [Field F]
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} (D : Lifts F n x) (R : RealOrder F)
    (σ : Pivot) (s : Signs) (M : Fin 4 → Fin 4 → ℕ)
    (nz : ∀ i j, i≠j → actualMinor x σ.val (D.z σ.val) s i j≠0)
    (h : ∀ i j, i≠j →
      R.ν (actualMinor x σ.val (D.z σ.val) s i j) = (M i j:ℝ)) :
    actualWidth D R (σ,s) =
      (OddCharge.range3 (M 0 1+M 2 3) (M 0 2+M 1 3) (M 0 3+M 1 2):ℝ) := by
  let mi i j := actualMinor x σ.val (D.z σ.val) s i j
  have pair_eq : fieldPair x D.z (liftIndex (σ,s)) =
      (mi 0 1*mi 2 3,mi 0 2*mi 1 3) := rfl
  have third_eq : (fieldPair x D.z (liftIndex (σ,s))).2 -
      (fieldPair x D.z (liftIndex (σ,s))).1 = mi 0 3*mi 1 2 :=
    pair_third_field x D.z _ _
  have nz' (i j : Fin 4) (d : i≠j) : mi i j≠0 := nz i j d
  change R.localWidth (fieldPair x D.z (liftIndex (σ,s)))=_
  unfold localWidth values width3
  dsimp only
  rw [third_eq,pair_eq]
  dsimp only
  rw [R.mul (nz' 0 1 (by decide)) (nz' 2 3 (by decide)),
      R.mul (nz' 0 2 (by decide)) (nz' 1 3 (by decide)),
      R.mul (nz' 0 3 (by decide)) (nz' 1 2 (by decide))]
  have h' (i j : Fin 4) (d : i≠j) : R.ν (mi i j) = (M i j:ℝ) := h i j d
  rw [h' 0 1 (by decide),h' 2 3 (by decide),h' 0 2 (by decide),h' 1 3 (by decide),
    h' 0 3 (by decide),h' 1 2 (by decide)]
  unfold OddCharge.range3
  rw [Nat.cast_sub (by
    exact (min_le_left _ _).trans (le_max_left _ _))]
  push_cast
  ac_rfl

/-- Build the exact old SignedMinorInput interface from checked
actual width and a normalized *pairwise* order table. The pair
table exposes arithmetic only; it has no collision or clean fields. -/
noncomputable def signedMinorInput_of_physicalOrders {F : Type*} [Field F]
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (D : Lifts F n x) (R : RealOrder F) (Q : Valuation F ℤᵐ⁰) (p : ℕ)
    (y : Pivot → Fin 4 → F) (M : Pivot → Signs → Fin 4 → Fin 4 → ℕ)
    (nz : ∀ (σ : Pivot) s i j, i≠j → actualMinor x σ.val (D.z σ.val) s i j≠0)
    (hi : ∀ σ s i j, OddSum.pivotVP n p ≤ 1 → i≠j →
      R.ν (actualMinor x σ.val (D.z σ.val) s i j) = (M σ s i j:ℝ))
    (hsym : ∀ σ s i j, M σ s i j = M σ s j i)
    (hwidth : ∀ σ s, OddSum.pivotVP n p < 2*(x 4).toNat.factorization p →
      actualWidth D R (σ,s) = modelWidth n (x 4).toNat p σ
        ((residueGauge Q (y σ) (y σ 0) s).2))
    (hbase : ∀ σ s i j, OddSum.pivotVP n p ≤ 1 → i≠j →
      (if gaugeEquiv Q (y σ) (y σ 0) s i = gaugeEquiv Q (y σ) (y σ 0) s j
        then 2*(x 4).toNat.factorization p else 0) ≤ M σ s i j)
    (hsum : ∀ σ (k : Fin 6) s, OddSum.pivotVP n p ≤ 1 →
      let i := physicalPairLo σ k
      let j := physicalPairHi σ k
      M σ s i j + M σ (OddCharge.flip i s) i j =
        2*(x 4).toNat.factorization p + actualCollision n p k)
    (hram : OddSum.pivotVP n p=1 → (x 4).toNat.factorization p=0) :
    SignedMinorInput D R p := by
  let u := (x 4).toNat.factorization p
  let bits (σ : Pivot) (s : Signs) := gaugeEquiv Q (y σ) (y σ 0) s
  let wid (v : PivotChoice) := OddCharge.range3
    (M v.1 v.2 0 1+M v.1 v.2 2 3) (M v.1 v.2 0 2+M v.1 v.2 1 3)
    (M v.1 v.2 0 3+M v.1 v.2 1 2)
  let rem (σ : Pivot) (k : Fin 6) (s : Signs) : ℕ :=
    let i := physicalPairLo σ k
    let j := physicalPairHi σ k
    signRemainder u (M σ s i j) (decide (bits σ s i=bits σ s j))
  refine ⟨fun σ => residueGauge Q (y σ) (y σ 0), hwidth, wid, ?_,
    physicalPairLo, rem, ?_,?_,?_⟩
  · intro v h
    exact (actualWidth_from_integral_pairs D R v.1 v.2 (M v.1 v.2)
      (nz v.1 v.2) (fun i j => hi v.1 v.2 i j h)).symm
  · intro σ k s h
    let i := physicalPairLo σ k
    let j := physicalPairHi σ k
    let t := OddCharge.flip i s
    let b := decide (bits σ s i=bits σ s j)
    have flip : decide (bits σ t i=bits σ t j) = !b := by
      have H := physical_gauge_flip Q (y σ) (y σ 0) σ k s
      change (bits σ t i=bits σ t j) ↔ (bits σ s i≠bits σ s j) at H
      by_cases hh : bits σ s i=bits σ s j
      · have hn := H.not.mpr (not_not.mpr hh)
        simp [b,hh,hn]
      · have hy := H.mpr hh
        simp [b,hh,hy]
    have ha : (if b then 2*u else 0) ≤ M σ s i j := by
      simpa [b,bits,u] using hbase σ s i j h (physicalPair_distinct σ k)
    have hb : (if !b then 2*u else 0) ≤ M σ t i j := by
      rw [← flip]
      simpa [bits,u] using hbase σ t i j h (physicalPair_distinct σ k)
    change signRemainder u (M σ s i j) b +
      signRemainder u (M σ t i j) (decide (bits σ t i=bits σ t j)) = _
    rw [flip]
    exact normalized_pair_flip b (hsum σ k s h) ha hb
  · intro σ s hn hz
    have hsmall : OddSum.pivotVP n p ≤ 1 := by omega
    have hclean := clean_physical_pairs σ u (M σ s) (hsym σ s) (bits σ s)
      (fun i j => hbase σ s i j hsmall) hz
    let r := bits σ s
    let v := fun i j => (2*u)*OddCharge.equalEdge r i j
    have hv (i j) (hn : i ≠ j) : M σ s i j=v i j := by
      rw [hclean i j hn]
      by_cases hh : r i=r j <;> simp [v,OddCharge.equalEdge,r] at *
    refine ⟨r,v,fun _ _ => rfl,?_⟩
    dsimp [wid]
    rw [hv 0 1 (by decide),hv 2 3 (by decide),hv 0 2 (by decide),hv 1 3 (by decide),
      hv 0 3 (by decide),hv 1 2 (by decide)]
  · intro σ s hn hz
    have hsmall : OddSum.pivotVP n p ≤ 1 := by omega
    have hclean := clean_physical_pairs σ u (M σ s) (hsym σ s) (bits σ s)
      (fun i j => hbase σ s i j hsmall) hz
    have hu : u=0 := hram hn
    have hv (i j) (hne : i ≠ j) : M σ s i j=0 := by
      rw [hclean i j hne,hu]
      split <;> simp
    dsimp [wid]
    rw [hv 0 1 (by decide),hv 2 3 (by decide),hv 0 2 (by decide),hv 1 3 (by decide),
      hv 0 3 (by decide),hv 1 2 (by decide)]
    rfl

#print axioms signedMinorInput_of_physicalOrders
#print axioms actualWidth_from_integral_pairs
#print axioms clean_physical_pairs
#print axioms physical_order_flip
#print axioms physical_gauge_flip
#print axioms near_first_of_strict_chart
#print axioms physicalPair_collision
end StrongRudin.FixedPivot.OddHandoff

