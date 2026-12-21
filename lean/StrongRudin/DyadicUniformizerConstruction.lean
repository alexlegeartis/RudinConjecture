import StrongRudin.DyadicUniformizerBasis
import StrongRudin.DyadicUniformizerPolynomial
import StrongRudin.DyadicValuationGenerator

namespace StrongRudin.Numeric
open WithZero IsLocalRing Polynomial
open scoped IntermediateField
noncomputable section

/-- The actual residue surjection and calibrated uniformizers produce the
block approximants, without introducing a separate degree or basis axiom. -/
theorem uniformizer_blocks_of_residue_surjection
    {U T : Type*} [Field U] [Field T] [Algebra U T]
    (V : Valuation U ℤᵐ⁰) (W : Valuation T ℤᵐ⁰)
    (π : T) (w : U) (d e : ℕ) (hd : 0 < d)
    (hπ : W π = exp (-(d:ℤ))) (hw : V w = exp (-1:ℤ))
    (hscale : ∀ a : U, W (algebraMap U T a) = (V a)^(d*e))
    (hmax : ∀ x : T, W x < 1 → W x ≤ W π)
    (resSurj : ∀ x : W.valuationSubring, ∃ a : V.valuationSubring,
      residue W.valuationSubring (integerLocalMap V W (algebraMap U T) (d*e) hscale a) =
        residue W.valuationSubring x) :
    ∀ (N : ℕ) (x : T), W x ≤ 1 →
      ∃ (c : Fin e → U) (r : T), W r ≤ 1 ∧
        x = (∑ i : Fin e, algebraMap U T (c i) * π^i.val) + (algebraMap U T w)^N*r := by
  let A := V.valuationSubring
  let B := W.valuationSubring
  let j := integerLocalMap V W (algebraMap U T) (d*e) hscale
  have pL : W π < 1 := by
    rw [hπ,← exp_zero,exp_lt_exp]
    omega
  have pN : W π ≠ 0 := by simp [hπ]
  let π₀ : B := ⟨π,pL.le⟩
  let w₀ : A := ⟨w,by
    change V w ≤ 1
    rw [hw,← exp_zero,exp_le_exp]
    decide⟩
  have lift (x : B) : ∃ a : A, x - j a ∈ Ideal.span {π₀} := by
    obtain ⟨a,ha⟩ := resSurj x
    have hsmall : W ((x:B)-j a : T) < 1 := by
      exact (Valuation.mem_maximalIdeal_iff T W).mp (Ideal.Quotient.eq.mp ha.symm)
    have hc : W (((x:B)-j a : T)/π) ≤ 1 := by
      rw [map_div₀,div_le_iff₀ (zero_lt_iff.mpr pN),one_mul]
      exact hmax _ hsmall
    refine ⟨a,Ideal.mem_span_singleton.mpr ⟨⟨((x:B)-j a : T)/π,hc⟩,?_⟩⟩
    apply Subtype.ext
    change ((x:B)-j a : T) = π * (((x:B)-j a : T)/π)
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ ((W.ne_zero_iff).mp pN)]
  let Ω := algebraMap U T w
  have heq : W Ω = (W π)^e := by
    rw [show Ω = algebraMap U T w by rfl,hscale,hw,hπ,← exp_nsmul,← exp_nsmul]
    simp only [Int.nsmul_eq_mul,Nat.cast_mul,mul_neg,mul_one]
    congr 1
    ring
  have hΩ : W Ω ≠ 0 := heq.trans_ne (pow_ne_zero _ pN)
  let u : B := ⟨π^e/Ω,by
    change W (π^e/Ω) ≤ 1
    rw [map_div₀,map_pow,← heq,div_self hΩ]⟩
  have he' : π₀^e = j w₀*u := by
    apply Subtype.ext
    change π^e = Ω*(π^e/Ω)
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ ((W.ne_zero_iff).mp hΩ)]
  intro N x hx
  obtain ⟨c,r,hh⟩ := uniformizer_block_expansion j π₀ lift e w₀ u he' N (⟨x,hx⟩:B)
  refine ⟨fun n => (c n:U),r,r.property,?_⟩
  have h := congrArg (algebraMap B T) hh
  simp only [map_add,map_mul,map_pow,map_sum] at h
  exact h

/-- A spanning independent family of the first e powers proves that the
uniformizer's own minimal polynomial has degree e. -/
theorem uniformizer_minpoly_degree_from_powers
    {U T : Type*} [Field U] [Field T] [Algebra U T]
    (π : T) (e : ℕ) (hlin : LinearIndependent U fun i : Fin e => π^i.val)
    (hspan : Submodule.span U (Set.range fun i : Fin e => π^i.val) = ⊤) :
    (minpoly U π).natDegree = e := by
  let b := Module.Basis.mk hlin hspan.symm.le
  let : FiniteDimensional U T := Module.Finite.of_basis b
  have htop : U⟮π⟯ = ⊤ := by
    apply top_unique
    have h : Submodule.span U (Set.range fun i : Fin e => π^i.val) ≤ U⟮π⟯.toSubmodule := by
      apply Submodule.span_le.mpr
      rintro x ⟨i,rfl⟩
      change π ^ i.val ∈ U⟮π⟯
      simpa only [zpow_natCast] using U⟮π⟯.pow_mem (IntermediateField.mem_adjoin_simple_self U π) (i.val:ℤ)
    rw [hspan] at h
    intro x hx
    exact h (Submodule.mem_top : x ∈ (⊤ : Submodule U T))
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral π),htop,
    IntermediateField.finrank_top',Module.finrank_eq_card_basis b,Fintype.card_fin]

/-- The chosen raw uniformizer generator divides the raw exponent of
any integral base uniformizer. In particular the relative scaling
factor is an integer found in the actual selected value group. -/
theorem raw_scale_dvd_of_uniformizer
    {L : Type*} [Field L] (W : Valuation L ℤᵐ⁰) (π a : L) (d r : ℕ)
    (hd : 0 < d) (hπ : W π = exp (-(d:ℤ)))
    (ha : W a = exp (-(r:ℤ))) (hmax : ∀ x : L, W x < 1 → W x ≤ W π) :
    d ∣ r := by
  have hlt : W π < 1 := by rw [hπ,← exp_zero,exp_lt_exp]; omega
  have h0 : W π ≠ 0 := by simp [hπ]
  have a0 : a ≠ 0 := (W.ne_zero_iff).mp (by simp [ha])
  obtain ⟨k,hk⟩ := raw_value_group_generated W π hlt h0 hmax a a0
  rw [hπ,ha] at hk
  have h := congrArg WithZero.log hk
  rw [WithZero.log_exp,WithZero.log_zpow,WithZero.log_exp,Int.zsmul_eq_mul] at h
  have dpos : (0:ℤ) < d := by exact_mod_cast hd
  have k0 : 0 ≤ k := by
    by_contra! hn
    have hh := mul_neg_of_neg_of_pos hn dpos
    have rr : (0:ℤ) ≤ r := by positivity
    nlinarith only [h,hh,rr]
  refine ⟨k.toNat,?_⟩
  have hcast : (k.toNat:ℤ) = k := Int.toNat_of_nonneg k0
  have H : (r:ℤ) = (d:ℤ) * (k.toNat:ℤ) := by
    rw [hcast]
    nlinarith only [h]
  exact_mod_cast H


#print axioms StrongRudin.Numeric.uniformizer_blocks_of_residue_surjection
#print axioms StrongRudin.Numeric.uniformizer_minpoly_degree_from_powers
#print axioms StrongRudin.Numeric.raw_scale_dvd_of_uniformizer

end
end StrongRudin.Numeric
