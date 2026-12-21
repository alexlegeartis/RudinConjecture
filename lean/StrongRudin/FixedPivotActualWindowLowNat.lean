import StrongRudin.FixedPivotLowNatArithmetic

namespace StrongRudin.FixedPivot.OddHandoff
open StrongRudin.Archimedean WithZero

theorem actualSlotPair_budget {n : Fin 5 → ℕ} (p : ℕ) (σ : Pivot)
    {i j : Fin 4} (hne : i≠j) :
    (OddSum.pivotDistance n (permSlot σ i)).factorization p +
      (OddSum.pivotDistance n (permSlot σ j)).factorization p ≤ OddSum.pivotVP n p := by
  let f (k : Fin 4) := (OddSum.pivotDistance n k).factorization p
  have hd : permSlot σ i ≠ permSlot σ j := fun h => hne (permSlot_injective σ h)
  have H := Finset.sum_le_sum_of_subset_of_nonneg
    (f:=f) (Finset.subset_univ ({permSlot σ i,permSlot σ j}:Finset (Fin 4)))
    (fun _ _ _ => Nat.zero_le _)
  rw [Finset.sum_pair hd] at H
  exact H

/-- Literal hNat for the currently selected chart and actual Lifts. -/
theorem actualWindow_hNat {F : Type*} [Field F] [CharZero F]
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} (D : Lifts F n x) (R : RealOrder F)
    (Q : Valuation F ℤᵐ⁰) {p : ℕ} [Fact p.Prime] {e : ℤ}
    (he : 0 < e) (hv2 : rawExponent Q (2:F)=0)
    (vrat : ∀ r : ℚ, r≠0 → rawExponent Q (r:F)=e*padicValRat p r)
    (real : ∀ t : F, R.ν t=(rawExponent Q t:ℝ)/(e:ℝ))
    {q a : ℤ} (hq : q≠0) (hn : StrictMono n) (xp : ∀ i, 0 < x i)
    (hc : IsCoprime (x 4) q) (hit : ∀ j, (x j)^2=q*(n j:ℤ)+a)
    (nz : ∀ (σ : Pivot) s i j, i≠j → actualMinor x σ.val (D.z σ.val) s i j≠0)
    (σ : Pivot) (s : Signs) (i j : Fin 4)
    (small : OddSum.pivotVP n p≤1) (hne : i≠j) :
    ∃ k : ℕ, R.ν (actualMinor x σ.val (D.z σ.val) s i j) = (k:ℝ) := by
  let t (l : Fin 4) : ℤ := if s l then x (σ.val (labelSlot l)) else -x (σ.val (labelSlot l))
  let d (l : Fin 4) : ℕ := OddSum.pivotDistance n (permSlot σ l)
  have dpos (l : Fin 4) : 0 < d l := by
    unfold d OddSum.pivotDistance
    exact Nat.sub_pos_of_lt (hn (Fin.castSucc_lt_last _))
  have de (l : Fin 4) : (d l:ℤ)=(n 4:ℤ)-n (σ.val (labelSlot l)) := by
    unfold d OddSum.pivotDistance
    have hle : n (permSlot σ l).castSucc ≤ n 4 := (hn (Fin.castSucc_lt_last _)).le
    rw [Int.ofNat_sub hle]
    change (n 4:ℤ) - (n (labelSlot (permSlot σ l)):ℤ) = (n 4:ℤ)-n (σ.val (labelSlot l))
    rw [labelSlot_permSlot]
  have zn (l : Fin 4) : (D.z σ.val l)^2=(d l:F) := by
    rw [D.z_sq,σ.property]
    have hh := congrArg (fun v : ℤ => (v:F)) (de l).symm
    push_cast at hh
    exact hh
  have tcast (l : Fin 4) : (t l:F)=signedRoot x σ.val s l := by
    unfold t signedRoot
    cases s l <;> simp
  have tn (l : Fin 4) : t l≠0 := by
    unfold t
    have h := (xp (σ.val (labelSlot l))).ne'
    split <;> simp [h]
  have te (l : Fin 4) : (t l)^2=(x 4)^2-q*(d l:ℤ) := by
    rw [de]
    have ht : (t l)^2=(x (σ.val (labelSlot l)))^2 := by unfold t; split <;> simp
    rw [ht]
    linear_combination hit (σ.val (labelSlot l))-hit 4
  have dg : (d j:ℤ)-(d i:ℤ)≠0 := by
    rw [de j,de i]
    intro h
    have he : n (σ.val (labelSlot i))=n (σ.val (labelSlot j)) := by omega
    have hh := congrArg Fin.val (hn.injective he)
    exact hne (permSlot_injective σ (Fin.ext hh))
  have dp (l : Fin 4) : padicValInt p (d l:ℤ)=(d l).factorization p := by
    have H := padicVal_rat_natAbs_factorization (p:=p) (t:=(d l:ℤ)) (by exact_mod_cast (dpos l).ne')
    rw [padicValRat.of_int,Int.natAbs_natCast] at H
    exact_mod_cast H
  have hm : (t i:F)*D.z σ.val j-(t j:F)*D.z σ.val i≠0 := by
    rw [tcast i,tcast j]
    exact nz σ s i j hne
  have hp : (t i:F)*D.z σ.val j+(t j:F)*D.z σ.val i≠0 := by
    rw [tcast i,tcast j]
    have H := nz σ (OddCharge.flip i s) i j hne
    have hh : actualMinor x σ.val (D.z σ.val) (OddCharge.flip i s) i j =
        -(signedRoot x σ.val s i*D.z σ.val j+signedRoot x σ.val s j*D.z σ.val i) := by
      unfold actualMinor signedRoot OddCharge.flip
      simp only [Function.update_self,Function.update_of_ne hne.symm]
      cases s i <;> simp <;> ring
    rwa [hh,ne_eq,neg_eq_zero] at H
  have low : padicValInt p (d i:ℤ)+padicValInt p (d j:ℤ)≤1 := by
    rw [dp i,dp j]
    exact (actualSlotPair_budget (n:=n) p σ hne).trans small
  obtain ⟨k,hk⟩ := actual_low_pair_natural Q he hv2 vrat hq (xp 4).ne' hc
    (tn i) (tn j) (by exact_mod_cast (dpos i).ne') (by exact_mod_cast (dpos j).ne')
    dg (te i) (te j) (by simpa using zn i) (by simpa using zn j) low hm hp
  rw [tcast i,tcast j] at hk
  refine ⟨k,?_⟩
  rw [real]
  change (rawExponent Q (signedRoot x σ.val s i*D.z σ.val j-
    signedRoot x σ.val s j*D.z σ.val i):ℝ)/(e:ℝ)=_
  rw [hk]
  push_cast
  have hE : (e:ℝ)≠0 := by exact_mod_cast he.ne'
  exact mul_div_cancel_left₀ _ hE

#print axioms actualWindow_hNat
end StrongRudin.FixedPivot.OddHandoff
