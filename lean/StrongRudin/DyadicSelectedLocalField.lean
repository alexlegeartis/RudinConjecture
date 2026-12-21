import StrongRudin.DyadicActualRatioTower
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace StrongRudin.Numeric
open IsDedekindDomain Filter WithZero StrongRudin.FixedPivot
open scoped NumberField IntermediateField Topology
noncomputable section

/-- The chosen completed inclusion really preserves the raw valuations with the exact
relative ramification factor. On nonzero elements this is transported from the global
inclusion by the two locally constant valuation spheres. -/
theorem chosen_completedMap_valuation
    {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] [IsScalarTower ℚ K F]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F))
    [w.asIdeal.LiesOver v.asIdeal] (x : v.adicCompletion K) :
    (Valued.v : Valuation (w.adicCompletion F) ℤᵐ⁰)
      (ActualCompletion.completedMap (K:=K) (L:=F) v w x) =
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) x ^ v.asIdeal.ramificationIdx' w.asIdeal := by
  let i := ActualCompletion.completedMap (K:=K) (L:=F) v w
  let V : Valuation (v.adicCompletion K) ℤᵐ⁰ := Valued.v
  let W : Valuation (w.adicCompletion F) ℤᵐ⁰ := Valued.v
  let e := v.asIdeal.ramificationIdx' w.asIdeal
  change W (i x) = V x ^ e
  have ep : e ≠ 0 := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ v.ne_bot
  by_cases hx : x = 0
  · simp [hx,ep]
  have hV : {y | V y = V x} ∈ 𝓝 x := Valued.locally_const ((V.ne_zero_iff).mpr hx)
  have hW : {y | W y = W (i x)} ∈ 𝓝 (i x) :=
    Valued.locally_const ((W.ne_zero_iff).mpr ((map_ne_zero i).mpr hx))
  have hW' : {y | W (i y) = W (i x)} ∈ 𝓝 x :=
    (ActualCompletion.completedMap_continuous (K:=K) (L:=F) v w).continuousAt.preimage_mem_nhds hW
  obtain ⟨y,hy⟩ := (v.denseRange_algebraMap K).mem_nhds (inter_mem hV hW')
  have hv' : V ((y:K) : v.adicCompletion K) = V x := hy.1
  have hw' : W (i (algebraMap K (v.adicCompletion K) y)) = W (i x) := hy.2
  rw [← hw',← hv']
  rw [show i = ActualCompletion.completedMap (K:=K) (L:=F) v w by rfl,
      ActualCompletion.completedMap_algebraMap]
  change W ((algebraMap K F y):w.adicCompletion F) = V ((y:K) : v.adicCompletion K) ^ e
  rw [show W = Valued.v by rfl, show V = Valued.v by rfl,
    w.valuedAdicCompletion_eq_valuation', v.valuedAdicCompletion_eq_valuation']
  exact (HeightOneSpectrum.valuation_liesOver F v w y).symm

/-- The actual chosen completion of a number field is nontrivially normed,
using its own finite-place norm and the actual surjective value group. -/
@[instance_reducible]
def actualCompletionNontriviallyNormed
    {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K)) :
    NontriviallyNormedField (v.adicCompletion K) := by
  refine { (inferInstance : NormedField (v.adicCompletion K)) with non_trivial := ?_ }
  let V : Valuation (v.adicCompletion K) ℤᵐ⁰ := Valued.v
  obtain ⟨t,ht⟩ := v.valuedAdicCompletion_surjective K (exp (1:ℤ))
  have ht' : 1 < V t := by
    rw [show V t = exp (1:ℤ) from ht,← exp_zero]
    exact exp_lt_exp.mpr (by decide)
  have hrt : V.restrict 1 < V.restrict t :=
    (Valuation.restrict_lt_iff V).mpr (by simpa using ht')
  refine ⟨t,?_⟩
  rw [Valued.toNormedField.norm_def]
  have hh : (Valuation.RankOne.hom V) (V.restrict 1) <
      (Valuation.RankOne.hom V) (V.restrict t) :=
    (Valuation.RankOne.strictMono V) hrt
  simpa only [map_one,NNReal.one_lt_coe] using hh

/-- Closedness and completeness are proved for the chosen *small* field,
not by replacing it with the ambient (possibly much larger) completion. -/
theorem selected_ratio_field_complete
    {K E : Type*} [NontriviallyNormedField K] [CompleteSpace K]
    [Field E] [UniformSpace E] [T2Space E] [IsUniformAddGroup E]
    [Algebra K E] [ContinuousSMul K E] {t₁ t₂ z₂ : E}
    (data : DyadicActualRatioTower (K:=K) t₁ t₂ z₂) :
    CompleteSpace K⟮t₁⟯⟮t₂⟯ := by
  have i₁ : IsIntegral K t₁ := IsIntegral.of_pow (by decide)
    (data.first_pow.symm ▸ isIntegral_algebraMap)
  have i₂ : IsIntegral K⟮t₁⟯ t₂ := IsIntegral.of_pow (by decide)
    (data.second_pow.symm ▸ isIntegral_algebraMap)
  let : FiniteDimensional K K⟮t₁⟯ := IntermediateField.adjoin.finiteDimensional i₁
  let : FiniteDimensional K⟮t₁⟯ K⟮t₁⟯⟮t₂⟯ := IntermediateField.adjoin.finiteDimensional i₂
  let : FiniteDimensional K K⟮t₁⟯⟮t₂⟯ := FiniteDimensional.trans K K⟮t₁⟯ K⟮t₁⟯⟮t₂⟯
  let T := K⟮t₁⟯⟮t₂⟯.restrictScalars K
  let : FiniteDimensional K T.toSubmodule := by
    change FiniteDimensional K K⟮t₁⟯⟮t₂⟯
    infer_instance
  have h := Submodule.complete_of_finiteDimensional T.toSubmodule
  exact completeSpace_coe_iff_isComplete.mpr h

#print axioms StrongRudin.Numeric.chosen_completedMap_valuation
#print axioms StrongRudin.Numeric.selected_ratio_field_complete

end
end StrongRudin.Numeric
