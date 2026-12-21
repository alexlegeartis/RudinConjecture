import StrongRudin.UniformizerRadicalRamification
import StrongRudin.OddCompositumPlaces
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.RingTheory.DedekindDomain.Different

open scoped IntermediateField NumberField
set_option synthInstance.maxHeartbeats 800
set_option maxHeartbeats 24000
namespace StrongRudin
open NumberField IsDedekindDomain WithZero

/-- Apply the genuine compatible-prime result to all four actual rings of integers.
The unit-radical application is required specifically at the resulting pair q,W. -/
theorem oddNumberFieldCompositumIndex
    {K T U M : Type*} [Field K] [Field T] [Field U] [Field M]
    [NumberField K] [NumberField T] [NumberField U] [NumberField M]
    [Algebra K T] [Algebra K U] [Algebra T M] [Algebra U M]
    [Algebra K M] [IsScalarTower K T M] [IsScalarTower K U M]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 T))
    [w.asIdeal.LiesOver v.asIdeal]
    (k : ℕ) (hk : 0 < k) (π : K) (r : U)
    (hπ : v.valuation K π = exp (-1:ℤ)) (hr : r^k = algebraMap K U π)
    (gen : K⟮r⟯ = ⊤)
    (hunit : ∀ (q : HeightOneSpectrum (𝓞 U)) (W : HeightOneSpectrum (𝓞 M)),
      W.asIdeal.LiesOver w.asIdeal → W.asIdeal.LiesOver q.asIdeal →
      q.asIdeal.LiesOver v.asIdeal → W.asIdeal.ramificationIdx (𝓞 U) = 1)
    (denom : k ∣ w.asIdeal.ramificationIdx (𝓞 K)) :
    w.asIdeal.ramificationIdx (𝓞 K) = k := by
  have : FaithfulSMul (𝓞 T) (𝓞 M) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingOfIntegers.algebraMap.injective T M)
  have : FaithfulSMul (𝓞 K) (𝓞 U) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingOfIntegers.algebraMap.injective K U)
  obtain ⟨q, W, hWw, hWq, hqv⟩ :=
    oddCompositumPlaces (U := 𝓞 U) (M := 𝓞 M) v w
  have : q.asIdeal.LiesOver v.asIdeal := hqv
  have : W.asIdeal.LiesOver w.asIdeal := hWw
  have : W.asIdeal.LiesOver q.asIdeal := hWq
  have haux := uniformizerRadical_ramification v q hk hπ hr gen
  have haux' : q.asIdeal.ramificationIdx (𝓞 K) = k := by
    rwa [← Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal q.asIdeal v.ne_bot]
  exact oddCompositumIndex w.asIdeal q.asIdeal W.asIdeal k haux'
    (hunit q W hWw hWq hqv) denom

#print axioms StrongRudin.oddNumberFieldCompositumIndex
end StrongRudin
