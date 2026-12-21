import StrongRudin.FixedPivotOddMinorConstructor
import StrongRudin.FixedPivotOddPlaceNormalization
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace StrongRudin.FixedPivot.OddHandoff
open StrongRudin.Archimedean RealOrder WithZero

theorem padicVal_rat_natAbs_factorization {p : ℕ} [Fact p.Prime] {t : ℤ} (ht : t≠0) :
    padicValRat p (t:ℚ) = (t.natAbs.factorization p:ℤ) := by
  rw [padicValRat.of_int]
  unfold padicValInt
  rw [padicValNat_def' (Fact.out : p.Prime).ne_one (Int.natAbs_ne_zero.mpr ht),
    Nat.multiplicity_eq_factorization Fact.out (Int.natAbs_ne_zero.mpr ht)]

theorem order_minor_symm {F : Type*} [Field F] {x : Fin 5 → ℤ}
    (R : RealOrder F) (σ : Pivot) (z : Fin 4 → F) (s : Signs) (i j : Fin 4) :
    R.ν (actualMinor x σ.val z s i j) = R.ν (actualMinor x σ.val z s j i) := by
  have he : actualMinor x σ.val z s i j = -actualMinor x σ.val z s j i := by
    unfold actualMinor
    ring
  rw [he,R.neg]

/-- The canonical physical order table has no choice or separate
promise of integrality: under exact natural order existence it is that
order, extracted from the actual real order on the same place. -/
noncomputable def physicalNatOrder {F : Type*} [Field F] {n : Fin 5 → ℕ}
    {x : Fin 5 → ℤ} (D : Lifts F n x) (R : RealOrder F)
    (σ : Pivot) (s : Signs) (i j : Fin 4) : ℕ :=
  (⌊R.ν (actualMinor x σ.val (D.z σ.val) s i j)⌋).toNat

theorem physicalNatOrder_spec {F : Type*} [Field F] {n : Fin 5 → ℕ}
    {x : Fin 5 → ℤ} (D : Lifts F n x) (R : RealOrder F)
    (σ : Pivot) (s : Signs) (i j : Fin 4)
    (h : ∃ k : ℕ, R.ν (actualMinor x σ.val (D.z σ.val) s i j) = (k:ℝ)) :
    R.ν (actualMinor x σ.val (D.z σ.val) s i j) =
      (physicalNatOrder D R σ s i j:ℝ) := by
  obtain ⟨k,he⟩ := h
  rw [physicalNatOrder,he]
  simp

theorem physicalNatOrder_symm {F : Type*} [Field F] {n : Fin 5 → ℕ}
    {x : Fin 5 → ℤ} (D : Lifts F n x) (R : RealOrder F)
    (σ : Pivot) (s : Signs) (i j : Fin 4) :
    physicalNatOrder D R σ s i j = physicalNatOrder D R σ s j i := by
  unfold physicalNatOrder
  rw [order_minor_symm]

/-- Discharge the natural baseline from the active chart. If the
pivot order is zero the same-sign baseline vanishes automatically. -/
theorem physicalNatOrder_baseline {F : Type*} [Field F] {n : Fin 5 → ℕ}
    {x : Fin 5 → ℤ} (D : Lifts F n x) (R : RealOrder F)
    (Q : Valuation F ℤᵐ⁰) (p : ℕ) (y : Pivot → Fin 4 → F)
    (σ : Pivot) (s : Signs) (i j : Fin 4)
    (small : OddSum.pivotVP n p ≤ 1)
    (hnat : ∃ k : ℕ, R.ν (actualMinor x σ.val (D.z σ.val) s i j) = (k:ℝ))
    (hc : OddSum.pivotVP n p < 2*(x 4).toNat.factorization p →
      R.ν (actualMinor x σ.val (D.z σ.val) s i j) =
      oddPairOrder ((x 4).toNat.factorization p:ℝ)
        (slotVal n p σ i) (slotVal n p σ j) (gapVal n p σ i j)
        (gaugeEquiv Q (y σ) (y σ 0) s i) (gaugeEquiv Q (y σ) (y σ 0) s j))
    (h0 : OddSum.pivotVP n p < 2*(x 4).toNat.factorization p →
      slotVal n p σ i + slotVal n p σ j = 0) :
    (if gaugeEquiv Q (y σ) (y σ 0) s i = gaugeEquiv Q (y σ) (y σ 0) s j
      then 2*(x 4).toNat.factorization p else 0) ≤ physicalNatOrder D R σ s i j := by
  by_cases hu : (x 4).toNat.factorization p = 0
  · rw [hu,mul_zero]
    simp
  · have act : OddSum.pivotVP n p < 2*(x 4).toNat.factorization p := by omega
    have h := hc act
    rw [physicalNatOrder_spec D R σ s i j hnat,oddPairOrder] at h
    by_cases he : gaugeEquiv Q (y σ) (y σ 0) s i = gaugeEquiv Q (y σ) (y σ 0) s j
    · rw [if_pos he] at h ⊢
      have gh : 0 ≤ gapVal n p σ i j := by unfold gapVal; positivity
      have hm : (2:ℝ)*((x 4).toNat.factorization p:ℝ) ≤
          (physicalNatOrder D R σ s i j:ℝ) := by linarith [h0 act]
      exact_mod_cast hm
    · rw [if_neg he]
      exact Nat.zero_le _

theorem slotVal_zero_of_pivotVP_zero {n : Fin 5 → ℕ} {p : ℕ}
    (h : OddSum.pivotVP n p=0) (σ : Pivot) (i : Fin 4) :
    slotVal n p σ i = 0 := by
  have hle := Finset.single_le_sum
    (s := (Finset.univ : Finset (Fin 4)))
    (f := fun j => (OddSum.pivotDistance n j).factorization p)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (permSlot σ i))
  change _ ≤ OddSum.pivotVP n p at hle
  rw [h] at hle
  unfold slotVal
  rw [Nat.eq_zero_of_le_zero hle, Nat.cast_zero]

/-- Eliminate the standalone SignedMinorInput object from the window:
only pointwise arithmetic on actual minor orders remains. -/
noncomputable def canonicalSignedMinorInput {F : Type*} [Field F]
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} (D : Lifts F n x) (R : RealOrder F)
    (Q : Valuation F ℤᵐ⁰) (p : ℕ) (y : Pivot → Fin 4 → F)
    (nz : ∀ (σ : Pivot) s i j, i≠j → actualMinor x σ.val (D.z σ.val) s i j≠0)
    (hNat : ∀ (σ : Pivot) s i j, OddSum.pivotVP n p ≤ 1 → i≠j →
      ∃ k : ℕ, R.ν (actualMinor x σ.val (D.z σ.val) s i j) = (k:ℝ))
    (hChart : ∀ (σ : Pivot) s i j, OddSum.pivotVP n p < 2*(x 4).toNat.factorization p → i≠j →
      R.ν (actualMinor x σ.val (D.z σ.val) s i j) =
      oddPairOrder ((x 4).toNat.factorization p:ℝ)
        (slotVal n p σ i) (slotVal n p σ j) (gapVal n p σ i j)
        (gaugeEquiv Q (y σ) (y σ 0) s i) (gaugeEquiv Q (y σ) (y σ 0) s j))
    (hTotal : ∀ (σ : Pivot) (k : Fin 6) s, OddSum.pivotVP n p ≤ 1 →
      let i := physicalPairLo σ k
      let j := physicalPairHi σ k
      R.ν (actualMinor x σ.val (D.z σ.val) s i j) +
        R.ν (actualMinor x σ.val (D.z σ.val) (OddCharge.flip i s) i j) =
        2*((x 4).toNat.factorization p:ℝ)+(actualCollision n p k:ℝ))
    (hram : OddSum.pivotVP n p=1 → (x 4).toNat.factorization p=0) :
    SignedMinorInput D R p := by
  refine signedMinorInput_of_physicalOrders D R Q p y (physicalNatOrder D R) nz ?_
    (physicalNatOrder_symm D R) ?_ ?_ ?_ hram
  · intro σ s i j small hne
    exact physicalNatOrder_spec D R σ s i j (hNat σ s i j small hne)
  · intro σ s act
    exact actualWidth_from_gauged_pairs D R Q (y σ) (y σ 0) σ s p
      (nz σ s) (fun i j hne => hChart σ s i j act hne)
  · intro σ s i j small hne
    apply physicalNatOrder_baseline D R Q p y σ s i j small
      (hNat σ s i j small hne) (fun act => hChart σ s i j act hne)
    intro act
    have h0 : OddSum.pivotVP n p=0 := by
      by_contra hn
      have he : OddSum.pivotVP n p=1 := by omega
      have := hram he
      omega
    rw [slotVal_zero_of_pivotVP_zero h0,slotVal_zero_of_pivotVP_zero h0,add_zero]
  · intro σ k s small
    let i := physicalPairLo σ k
    let j := physicalPairHi σ k
    have hne : i≠j := physicalPair_distinct σ k
    have ho := hTotal σ k s small
    change R.ν (actualMinor x σ.val (D.z σ.val) s i j)+
      R.ν (actualMinor x σ.val (D.z σ.val) (OddCharge.flip i s) i j)=_ at ho
    rw [physicalNatOrder_spec D R σ s i j (hNat σ s i j small hne),
      physicalNatOrder_spec D R σ (OddCharge.flip i s) i j
        (hNat σ (OddCharge.flip i s) i j small hne)] at ho
    exact_mod_cast ho

/-- The actual minor and the physical flip have the precise normalized
total required by canonicalSignedMinorInput. This holds at every odd prime,
without the small pivot budget. -/
theorem actualMinor_flip_total {F : Type*} [Field F] [CharZero F]
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} (D : Lifts F n x) (R : RealOrder F)
    {p : ℕ} [Fact p.Prime] {q a : ℤ} (hn : StrictMono n) (hb : 0 < x 4)
    (hit : ∀ j, (x j)^2=q*(n j:ℤ)+a)
    (hZ : ∀ t : ℤ, t≠0 → R.ν (t:F)=(t.natAbs.factorization p:ℝ))
    (σ : Pivot) (k : Fin 6) (s : Signs)
    (nz : ∀ s i j, i≠j → actualMinor x σ.val (D.z σ.val) s i j≠0) :
    let i := physicalPairLo σ k
    let j := physicalPairHi σ k
    R.ν (actualMinor x σ.val (D.z σ.val) s i j) +
      R.ν (actualMinor x σ.val (D.z σ.val) (OddCharge.flip i s) i j) =
      2*((x 4).toNat.factorization p:ℝ)+(actualCollision n p k:ℝ) := by
  dsimp only
  let i := physicalPairLo σ k
  let j := physicalPairHi σ k
  let z := D.z σ.val
  let g : ℤ := (n (σ.val (labelSlot i)):ℤ) - n (σ.val (labelSlot j))
  have hij : i≠j := physicalPair_distinct σ k
  have hg : g≠0 := by
    refine sub_ne_zero.mpr ?_
    intro he
    exact hij (permSlot_injective σ (by
      have hh : n (σ.val (labelSlot i))=n (σ.val (labelSlot j)) := by exact_mod_cast he
      have hk := congrArg Fin.val (hn.injective hh)
      exact Fin.ext hk))
  have hsigned (l : Fin 4) : (signedRoot x σ.val s l : F)^2 =
      (q:F)*(n (σ.val (labelSlot l)):F)+a := by
    have hh : ((x (σ.val (labelSlot l)):F)^2) = (q:F)*(n (σ.val (labelSlot l)):F)+a := by
      exact_mod_cast hit (σ.val (labelSlot l))
    unfold signedRoot
    split <;> simpa
  have hflip : actualMinor x σ.val z (OddCharge.flip i s) i j =
      -plusMinor x σ.val z s i j := by
    unfold actualMinor plusMinor signedRoot
    rw [OddCharge.flip]
    simp only [Function.update_self,Function.update_of_ne hij.symm]
    cases s i <;> simp <;> ring
  have hp : plusMinor x σ.val z s i j≠0 :=
    fun hh => nz (OddCharge.flip i s) i j hij (by rw [hflip,hh,neg_zero])
  have hprod : actualMinor x σ.val z s i j * plusMinor x σ.val z s i j =
      (((x 4)^2*g:ℤ):F) := by
    unfold actualMinor plusMinor
    calc
      _ = (signedRoot x σ.val s i)^2*(z j)^2 -
          (signedRoot x σ.val s j)^2*(z i)^2 := by ring
      _ = _ := by
        rw [show (z j)^2 = (n (σ.val 4):F)-n (σ.val (labelSlot j)) from D.z_sq _ _,
          show (z i)^2 = (n (σ.val 4):F)-n (σ.val (labelSlot i)) from D.z_sq _ _,
          hsigned i,hsigned j,σ.property]
        unfold g
        push_cast
        have HH : (x 4:F)^2 = (q:F)*(n 4:F)+a := by exact_mod_cast hit 4
        rw [HH]
        ring
  change R.ν (actualMinor x σ.val z s i j)+R.ν (actualMinor x σ.val z (OddCharge.flip i s) i j)=_
  rw [hflip,R.neg,← R.mul (nz s i j hij) hp,hprod,
    hZ _ (mul_ne_zero (pow_ne_zero _ hb.ne') hg),Int.natAbs_mul,Int.natAbs_pow,
    Nat.factorization_mul (pow_ne_zero _ (Int.natAbs_ne_zero.mpr hb.ne'))
      (Int.natAbs_ne_zero.mpr hg),Finsupp.add_apply,Nat.cast_add,Nat.factorization_pow,Finsupp.smul_apply]
  have H : (x 4).natAbs=(x 4).toNat := by omega
  rw [H, ← physicalPair_collision hn p σ k]
  unfold gapVal g
  simp [i,j,Nat.cast_mul]

theorem one_pivotVP_pivot_zero {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    {p : ℕ} [Fact p.Prime] {q a : ℤ}
    (hq : q≠0) (hn : StrictMono n) (xp : ∀ i, 0 < x i)
    (hit : ∀ i, (x i)^2=q*(n i:ℤ)+a)
    (cop : IsCoprime (x 4) q) (hr : OddSum.pivotVP n p=1) :
    (x 4).toNat.factorization p=0 := by
  have he : ∃ i : Fin 4, (OddSum.pivotDistance n i).factorization p=1 := by
    unfold OddSum.pivotVP at hr
    rw [Fin.sum_univ_four] at hr
    by_contra! hc
    have h0 := hc 0; have h1 := hc 1; have h2 := hc 2; have h3 := hc 3
    omega
  obtain ⟨i,hi⟩ := he
  let d := OddSum.pivotDistance n i
  have hdp : 0 < d := Nat.sub_pos_of_lt (hn (Fin.castSucc_lt_last i))
  have hdZ : padicValInt p (d:ℤ)=1 := by
    have h := padicVal_rat_natAbs_factorization (p:=p) (t:=d) (by exact_mod_cast hdp.ne')
    rw [padicValRat.of_int,Int.natAbs_natCast] at h
    change d.factorization p = 1 at hi
    rw [hi] at h
    exact_mod_cast h
  have hD : (d:ℤ)=(n 4:ℤ)-n i.castSucc := by
    unfold d OddSum.pivotDistance
    exact Int.ofNat_sub (hn (Fin.castSucc_lt_last i)).le
  have hx : (x i.castSucc)^2=(x 4)^2-q*(d:ℤ) := by
    rw [hD]
    linear_combination hit i.castSucc-hit 4
  have h := pivot_val_zero_of_dist_one hq (xp 4).ne' (xp i.castSucc).ne' hdZ cop hx
  have H := padicVal_rat_natAbs_factorization (p:=p) (t:=x 4) (xp 4).ne'
  rw [padicValRat.of_int,h,Nat.cast_zero, show (x 4).natAbs=(x 4).toNat by have := xp 4; omega] at H
  exact_mod_cast H.symm

#print axioms one_pivotVP_pivot_zero
#print axioms actualMinor_flip_total
#print axioms canonicalSignedMinorInput
#print axioms physicalNatOrder_baseline
#print axioms physicalNatOrder_spec
#print axioms padicVal_rat_natAbs_factorization
end StrongRudin.FixedPivot.OddHandoff
