import StrongRudin.DyadicUnramifiedFirstCoefficients

namespace StrongRudin.FixedPivot.FontaineSource
open FontaineBridge SpectralPaper Polynomial WithZero
open scoped NumberField IntermediateField
noncomputable section

/-- An integral polynomial over a valued field lifts to its valuation ring
with exactly the same coefficients and hence the same ordinary derivative. -/
theorem exists_valuation_poly_lift {U : Type*} [Field U]
    (V : Valuation U ℤᵐ⁰) (P : U[X]) (hc : ∀ i, V (P.coeff i) ≤ 1) :
    ∃ Q : V.valuationSubring[X], Q.map V.valuationSubring.subtype = P := by
  refine ⟨∑ i ∈ Finset.range (P.natDegree+1),
      C (⟨P.coeff i,hc i⟩ : V.valuationSubring) * X^i,?_⟩
  simp only [Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_pow,Polynomial.map_X,ValuationSubring.subtype_apply]
  exact (Polynomial.as_sum_range_C_mul_X_pow P).symm

variable {F : Type*} [Field F] [NumberField F]
local notation "P[" v "]" => NumberFieldWeights.p v
local instance integralRootJetPrime (v : V F) : Fact P[v].Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local instance integralRootJetNonunit (v : V F) : Fact (¬ IsUnit (P[v] : 𝓞_ℂ_[P[v]])) :=
  ⟨cpInt_prime_nonunit P[v]⟩
variable {v : V F} {E : Type*} [Field E] [Algebra ℚ_[P[v]] E]

/-- The literal first coefficient of an integral root is bounded using
its actual polynomial over the valued field, without a supplied lift. -/
theorem LocalJet.valuation_root_derivative_mem_bounded
    (J : LocalJet v E) {U : Type*} [Field U] [Algebra U E]
    (VU : Valuation U ℤᵐ⁰) (M B : ℝ) (hM : 1 ≤ M) (hMB : M ≤ B)
    {t : E} (ht : ‖J.emb t‖ ≤ 1)
    (hc : ∀ a : VU.valuationSubring, algebraMap U E (a:U) ∈ J.boundedIntegers M hM)
    (P : U[X]) (intP : ∀ i, VU (P.coeff i) ≤ 1) (root : aeval t P = 0)
    (lower : M ≤ ‖J.emb (aeval t P.derivative)‖ * B) :
    t ∈ J.boundedIntegers B (hM.trans hMB) := by
  let R := VU.valuationSubring
  let : Algebra R E := ((algebraMap U E).comp R.subtype).toAlgebra
  let : IsScalarTower R U E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  obtain ⟨Q,hQ⟩ := exists_valuation_poly_lift VU P intP
  have hQ' : Q.map (algebraMap R U) = P := hQ
  apply J.root_derivative_mem_bounded M B hM hMB ht hc Q
  · rw [← Polynomial.aeval_map_algebraMap U t Q,hQ',root]
  · rw [← Polynomial.aeval_map_algebraMap U t Q.derivative,
        ← Polynomial.derivative_map,hQ']
    exact lower

/-- If the actual generator has bounded first coefficient, powers of it
with coefficients in the same integral subfield preserve that bound. -/
theorem LocalJet.integral_power_expansion_mem_bounded {U : Type*} [Field U] [Algebra U E]
    (J : LocalJet v E) (VU : Valuation U ℤᵐ⁰) {M B : ℝ} (hM : 1 ≤ M) (hMB : M ≤ B)
    (hc : ∀ a : VU.valuationSubring, algebraMap U E (a:U) ∈ J.boundedIntegers M hM)
    {π x : E} (hπ : π ∈ J.boundedIntegers B (hM.trans hMB))
    {e : ℕ} (c : Fin e → VU.valuationSubring)
    (hx : x = ∑ i, algebraMap U E (c i:U) * π^i.val) :
    x ∈ J.boundedIntegers B (hM.trans hMB) := by
  let S := J.boundedIntegers B (hM.trans hMB)
  have hcoef (a : VU.valuationSubring) : algebraMap U E (a:U) ∈ S :=
    ⟨(hc a).1,fun δ hδ => ((hc a).2 δ hδ).trans hMB⟩
  rw [hx]
  apply S.sum_mem
  intro i _
  exact S.mul_mem (hcoef (c i)) (S.pow_mem hπ _)

#print axioms StrongRudin.FixedPivot.FontaineSource.LocalJet.integral_power_expansion_mem_bounded

end
end StrongRudin.FixedPivot.FontaineSource

#print axioms StrongRudin.FixedPivot.FontaineSource.exists_valuation_poly_lift
#print axioms StrongRudin.FixedPivot.FontaineSource.LocalJet.valuation_root_derivative_mem_bounded
