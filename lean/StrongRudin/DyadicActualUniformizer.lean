import StrongRudin.DyadicNormalizeValueGroup
import StrongRudin.DyadicUnramifiedResidueMap
import Mathlib.Topology.Algebra.Valued.NormedValued

namespace StrongRudin.Numeric
open Polynomial IsLocalRing WithZero
open scoped IntermediateField NNReal
noncomputable section

/-- An actual totally ramified power basis over the primitive unramified
intermediate. Both raw scales are recorded; no unproved identification
with the ambient uniformizer is required. -/
def ActualUniformizerSplice {K T : Type*} [Field K] [Field T] [Algebra K T]
    (W : Valuation T ℤᵐ⁰) (b : W.valuationSubring) (r : ℕ) : Prop :=
  let U := K⟮(b:T)⟯
  ∃ (VU : Valuation U ℤᵐ⁰) (VT : Valuation T ℤᵐ⁰) (π : T) (w : U) (d e : ℕ),
    ∃ hU : ∀ a : U, W (algebraMap U T a) = VU a^r,
    0 < d ∧ 0 < e ∧ r = d*e ∧
    Function.Surjective VU ∧ Function.Surjective VT ∧
    (∀ x : T, W x = VT x^d) ∧
    (∀ a : U, VT (algebraMap U T a) = VU a^e) ∧
    VU w = exp (-1:ℤ) ∧ VT π = exp (-1:ℤ) ∧
    (∀ y : W.valuationSubring, ∃ a : VU.valuationSubring,
      residue W.valuationSubring (integerLocalMap VU W (algebraMap U T) r hU a) =
        residue W.valuationSubring y) ∧
    LinearIndependent U (fun i : Fin e => π^i.val) ∧
    Submodule.span U (Set.range fun i : Fin e => π^i.val) = ⊤ ∧
    Module.finrank U T = e ∧ (minpoly U π).natDegree = e ∧
    VU ((minpoly U π).coeff 0) = exp (-1:ℤ) ∧
    ∀ i < e, VU ((minpoly U π).coeff i) < 1

theorem exponent_pow_neg_one (r : ℕ) :
    (exp (-1:ℤ))^r = exp (-(r:ℤ)) := by
  rw [← exp_nsmul,Int.nsmul_eq_mul,mul_neg,mul_one]

/-- Instantiate the residue-lift, digit blocks and power-basis theorems
in the same small field and for the same Hensel generator. -/
theorem actual_uniformizer_splice
    {K T : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [Field T] [Valued T ℤᵐ⁰] [T2Space T] [Algebra K T] [ContinuousSMul K T]
    (V : Valuation K ℤᵐ⁰) (hV : Function.Surjective V)
    (r : ℕ) (hr : r ≠ 0)
    (hscale : ∀ x : K, (Valued.v : Valuation T ℤᵐ⁰) (algebraMap K T x) = V x^r)
    (b : (Valued.v : Valuation T ℤᵐ⁰).valuationSubring) (hb : IsIntegral K (b:T))
    (hvalue : ∀ y : K⟮(b:T)⟯, ∃ c : K, (Valued.v : Valuation T ℤᵐ⁰) (y:T) =
      (Valued.v : Valuation T ℤᵐ⁰) (algebraMap K T c))
    (hgen :
      let W : Valuation T ℤᵐ⁰ := Valued.v
      let i := integerLocalMap V W (algebraMap K T) r hscale
      let _ : Algebra V.valuationSubring W.valuationSubring := i.toAlgebra
      let _ : IsLocalHom (algebraMap V.valuationSubring W.valuationSubring) :=
        integerLocalMap_isLocal V W (algebraMap K T) r hr hscale
      IsIntegral (ResidueField V.valuationSubring) (residue W.valuationSubring b) ∧
      (ResidueField V.valuationSubring)⟮residue W.valuationSubring b⟯ = ⊤) :
    ActualUniformizerSplice (K:=K) (Valued.v : Valuation T ℤᵐ⁰) b r := by
  let W : Valuation T ℤᵐ⁰ := Valued.v
  let U := K⟮(b:T)⟯
  let WU : Valuation U ℤᵐ⁰ := W.comap U.subtype
  obtain ⟨w0,hw0⟩ := hV (exp (-1:ℤ))
  let w : U := algebraMap K U w0
  have hw' : WU w = exp (-(r:ℤ)) := by
    change W (algebraMap K T w0) = _
    rw [hscale,hw0,exponent_pow_neg_one]
  have hwlt : WU w < 1 := by
    rw [hw',← exp_zero,exp_lt_exp]
    omega
  have hw0' : WU w ≠ 0 := by simp [hw']
  have hmU (x : U) (hx : WU x < 1) : WU x ≤ WU w := by
    obtain ⟨c,hc⟩ := hvalue x
    change WU x = W (algebraMap K T c) at hc
    rw [hscale] at hc
    have hcl : V c < 1 := by
      by_contra! h
      rw [hc] at hx
      exact hx.not_ge (one_le_pow₀ h)
    have hle : V c ≤ exp (-1:ℤ) := by
      by_cases hz : V c = 0
      · simp [hz]
      · have H := (log_lt_log hz one_ne_zero).mpr hcl
        rw [log_one] at H
        exact (log_le_log hz (by simp)).mp (by rw [log_exp]; omega)
    rw [hc,hw',← exponent_pow_neg_one]
    exact pow_le_pow_left' hle _
  obtain ⟨VU,hVU,huw,hU⟩ :=
    normalized_restriction_of_largest_subunit WU w r (Nat.pos_of_ne_zero hr) hw' hmU
  have hU' (a : U) : W (algebraMap U T a) = VU a^r := hU a
  obtain ⟨π,hπ,hπ₀,hmT⟩ := largest_subunit_value W
    ⟨algebraMap U T w,hwlt,hw0'⟩
  obtain ⟨d,hd,hπ'⟩ := raw_uniformizer_exponent W hπ hπ₀
  obtain ⟨e,he⟩ := raw_scale_dvd_of_uniformizer W π (algebraMap U T w) d r hd hπ' hw' hmT
  have hep : 0 < e := by
    by_contra! H
    exact hr (by simpa [Nat.eq_zero_of_le_zero H] using he)
  have hscaled (a : U) : W (algebraMap U T a) = VU a^(d*e) := by rw [hU',← he]
  obtain ⟨VT,hVT,hVTπ,hVTscale⟩ := normalized_restriction_of_largest_subunit W π d hd hπ' hmT
  have hrelative (a : U) : VT (algebraMap U T a) = VU a^e := by
    apply (pow_left_inj₀ zero_le zero_le hd.ne').mp
    rw [← hVTscale,hscaled,← pow_mul,mul_comm e d]
  have hsurj := primitive_lift_residue_surj V W r hr hscale b hgen VU hU'
  have hsurj' (y : W.valuationSubring) : ∃ a : VU.valuationSubring,
      residue W.valuationSubring (integerLocalMap VU W (algebraMap U T) (d*e) hscaled a) =
        residue W.valuationSubring y := by
    obtain ⟨a,ha⟩ := hsurj y
    exact ⟨a,ha⟩
  have blocks := uniformizer_blocks_of_residue_surjection VU W π w d e hd hπ' huw hscaled hmT hsurj'
  let : Valued U ℤᵐ⁰ := valued_subfield U.toSubfield w hwlt hw0'
  let : WU.RankLeOne :=
    { hom' := (WithZeroMulInt.toNNReal (e:=2) (by norm_num)).comp MonoidWithZeroHom.ValueGroup₀.embedding
      strictMono' := (WithZeroMulInt.toNNReal_strictMono (by norm_num : (1:ℝ≥0) < 2)).comp
        MonoidWithZeroHom.ValueGroup₀.embedding_strictMono }
  let : (Valued.v : Valuation U ℤᵐ⁰).RankOne :=
    Valuation.RankLeOne.rankOne_of_exists WU ⟨w,(WU.ne_zero_iff).mp hw0',hwlt.ne⟩
  let : NontriviallyNormedField U := Valued.toNontriviallyNormedField U ℤᵐ⁰
  let : FiniteDimensional K U := IntermediateField.adjoin.finiteDimensional hb
  let : CompleteSpace U := completeSpace_coe_iff_isComplete.mpr
    (Submodule.complete_of_finiteDimensional U.toSubmodule)
  let : ContinuousSMul U T := ⟨by
    change Continuous (fun p : U × T => (p.1:T) * p.2)
    exact (continuous_subtype_val.comp continuous_fst).mul continuous_snd⟩
  have lin := uniformizer_powers_independent VU W π d e hd hπ' hscaled
  have span := uniformizer_powers_span_of_blocks π e w hwlt hw0' blocks
  let basis := uniformizer_basis_of_blocks VU π d e hd hπ' hscaled w hwlt hw0' blocks
  let : FiniteDimensional U T := Module.Finite.of_basis basis
  have deg := uniformizer_minpoly_degree_from_powers π e lin span
  have rank : Module.finrank U T = e := (Module.finrank_eq_card_basis basis).trans (Fintype.card_fin e)
  have ei := uniformizer_relation_eisenstein_values VU W (minpoly U π)
    (minpoly.monic (Algebra.IsIntegral.isIntegral π)) (by rw [deg]; exact hep) d hd π hπ'
    (fun a => by rw [deg]; exact hscaled a) (minpoly.aeval U π)
  exact ⟨VU,VT,π,w,d,e,hU',hd,hep,he,hVU,hVT,hVTscale,hrelative,huw,hVTπ,hsurj,lin,span,rank,deg,
    ei.1,fun i hi => ei.2 i (by rw [deg]; exact hi)⟩

#print axioms StrongRudin.Numeric.actual_uniformizer_splice

end
end StrongRudin.Numeric
