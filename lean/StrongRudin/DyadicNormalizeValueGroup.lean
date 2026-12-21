import StrongRudin.DyadicUniformizerConstruction
import Mathlib.RingTheory.Valuation.Discrete.RankOne

namespace StrongRudin.Numeric
open WithZero MonoidWithZeroHom MonoidWithZeroHom.ValueGroup₀
open Valuation.IsRankOneDiscrete LinearOrderedCommGroup
noncomputable section

theorem raw_uniformizer_exponent
    {F : Type*} [Field F] (W : Valuation F ℤᵐ⁰) {w : F}
    (hw : W w < 1) (hw₀ : W w ≠ 0) :
    ∃ r : ℕ, 0 < r ∧ W w = exp (-(r:ℤ)) := by
  have hn : (W w).log < 0 := by
    simpa only [log_one] using (log_lt_log hw₀ one_ne_zero).mpr hw
  have hc : ((-(W w).log).toNat : ℤ) = -(W w).log :=
    Int.toNat_of_nonneg (by omega)
  refine ⟨(-(W w).log).toNat,by omega,?_⟩
  rw [hc, neg_neg, exp_log hw₀]

/-- Normalize the value group of a genuine restricted rank-one discrete valuation,
rather than pretend the ambient raw value group is already attained. -/
theorem normalized_restriction_of_largest_subunit
    {F : Type*} [Field F] (W : Valuation F ℤᵐ⁰) (w : F) (r : ℕ)
    (hr : 0 < r) (hw : W w = exp (-(r:ℤ)))
    (hmax : ∀ y : F, W y < 1 → W y ≤ W w) :
    ∃ V : Valuation F ℤᵐ⁰, Function.Surjective V ∧
      V w = exp (-1:ℤ) ∧ ∀ y : F, W y = (V y)^r := by
  have hwlt : W w < 1 := by
    rw [hw,← exp_zero,exp_lt_exp]
    omega
  have hwnz : W w ≠ 0 := by simp [hw]
  let g := Units.mk0 (W w) hwnz
  have hg : Subgroup.zpowers g = valueGroup (.ofClass W) := by
    ext γ
    constructor
    · intro h
      obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp h
      apply Subgroup.zpow_mem
      have H : (g:ℤᵐ⁰) ∈ Set.range W \ {0} := ⟨⟨w,rfl⟩,hwnz⟩
      change (g:ℤᵐ⁰) ∈ Set.range (⇑(MonoidWithZeroHom.ofClass W)) \ {0} at H
      rw [← valueGroup_eq_range] at H
      obtain ⟨a,ha,ha'⟩ := H
      exact (Units.ext ha') ▸ ha
    · intro h
      have H : (γ:ℤᵐ⁰) ∈ Units.val '' (valueGroup (.ofClass W) : Set (ℤᵐ⁰)ˣ) :=
        ⟨γ,h,rfl⟩
      rw [valueGroup_eq_range] at H
      obtain ⟨⟨x,hx⟩,hx₀⟩ := H
      change W x = γ at hx
      have nx : x ≠ 0 := (W.ne_zero_iff).mp (hx.trans_ne hx₀)
      obtain ⟨k,hk⟩ := raw_value_group_generated W w hwlt hwnz hmax x nx
      refine Subgroup.mem_zpowers_iff.mpr ⟨k,Units.ext ?_⟩
      rw [Units.val_zpow_eq_zpow_val]
      exact hk.symm.trans hx
  let : W.IsRankOneDiscrete := ⟨⟨g,hg,hwlt⟩⟩
  have hg' : generator W = g :=
    (valueGroup_genLTOne_eq_generator W).symm.trans
      ((valueGroup (.ofClass W)).genLTOne_unique hwlt hg).symm
  let E := valueGroup₀_equiv_withZeroMulInt W
  let V := W.restrict.map (.ofClass E) (valueGroup₀_equiv_withZeroMulInt_strictMono W).monotone
  have Hv (x : F) : V x = E (W.restrict x) := rfl
  have hwr : W.restrict w = (generator' W : ValueGroup₀ (.ofClass W)) := by
    apply embedding_strictMono.injective
    rw [Valuation.embedding_restrict,embedding_generator',hg']
    rfl
  refine ⟨V,E.surjective.comp (restrict₀_surjective (.ofClass W)),?_,?_⟩
  · rw [Hv,hwr,← zpow_one (generator' W : ValueGroup₀ (.ofClass W))]
    exact valueGroup₀_equiv_withZeroMulInt_apply_zpow W 1
  · intro y
    by_cases hy : y = 0
    · simp [hy,hr.ne']
    obtain ⟨k,hk⟩ := raw_value_group_generated W w hwlt hwnz hmax y hy
    have h' : W.restrict y = W.restrict w ^ k := by
      apply embedding_strictMono.injective
      rw [map_zpow₀,Valuation.embedding_restrict,Valuation.embedding_restrict,hk]
    rw [Hv,h',hwr,valueGroup₀_equiv_withZeroMulInt_apply_zpow, hk, hw,
      ← exp_nsmul, ← exp_zsmul]
    simp only [Int.nsmul_eq_mul,Int.zsmul_eq_mul]
    congr 1
    ring

#print axioms StrongRudin.Numeric.raw_uniformizer_exponent
#print axioms StrongRudin.Numeric.normalized_restriction_of_largest_subunit

end
end StrongRudin.Numeric
