import StrongRudin.DyadicBaseField
import StrongRudin.DyadicSquareClasses
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.RamificationInertia.Valuation

namespace StrongRudin.Numeric
open IsDedekindDomain WithZero
open scoped NumberField IntermediateField
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private def rationalTwo : HeightOneSpectrum ℤ :=
  (Rat.HeightOneSpectrum.primesEquiv (R:=ℤ)).symm ⟨2,Nat.prime_two⟩

private theorem rationalTwo_ideal : rationalTwo.asIdeal = dyadicPrime := by
  change (Ideal.span {(2:ℤ)}).map
    (Rat.IsIntegralClosure.intEquiv ℤ).symm.toRingHom = Ideal.span {(2:ℤ)}
  rw [Ideal.map_span,Set.image_singleton,map_ofNat]

variable {K : Type*} [Field K] [NumberField K]

/-- Actual extension to the selected completion: first identify the rational
dyadic completion with `ℚ₂`, then apply the continuous map induced by the
global inclusion `ℚ → K` at the specified prime over 2. -/
def dyadicPadicEmbedding
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver dyadicPrime] :
    ℚ_[2] →+* v.adicCompletion K := by
  let : v.asIdeal.LiesOver rationalTwo.asIdeal := by
    rw [rationalTwo_ideal]
    infer_instance
  let j : WithVal (rationalTwo.valuation ℚ) →+* WithVal (v.valuation K) :=
    algebraMap (WithVal (rationalTwo.valuation ℚ)) (WithVal (v.valuation K))
  have hj : UniformContinuous j :=
    rationalTwo.uniformContinuous_algebraMap_liesOver (K:=ℚ) K v
  exact (HeightOneSpectrum.adicCompletion.equiv K v).symm.toRingHom.comp
    ((UniformSpace.Completion.mapRingHom j hj.continuous).comp
    ((HeightOneSpectrum.adicCompletion.equiv ℚ rationalTwo).toRingHom.comp
      (Padic.adicCompletionEquiv ℤ ⟨2,Nat.prime_two⟩).toAlgEquiv.toRingEquiv.toRingHom))

theorem dyadic_completion_contains_padic_roots
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver dyadicPrime]
    (z a : K) (hz : z^4 = -1) (ha : a^2-a-1=0) (x : ℚ_[2]) :
    ∃ r : v.adicCompletion K, r^2 = dyadicPadicEmbedding v x := by
  let j := dyadicPadicEmbedding v
  let : Algebra ℚ_[2] (v.adicCompletion K) := j.toAlgebra
  let k := algebraMap K (v.adicCompletion K)
  have hz' : (k z)^4 = -1 :=
    (map_pow k z 4).symm.trans (by simp [hz])
  have ha' : (k a)^2 - k a - 1 = 0 := by
    have h := congrArg k ha
    simpa only [map_pow,map_sub,map_one,map_zero] using h
  exact dyadic_roots_in_extension (k z) (k a) hz' ha' x

/-- Both results refer to one and the same selected dyadic completion of
`ℚ(ζ₈,α)`: absolute ramification 4 and all roots over the actual embedded `ℚ₂`. -/
theorem dyadicBase_completion_ready {E : Type*} [Field E] [CharZero E]
    (z a : E) (hz : z^4 = -1) (ha : a^2-a-1=0) :
    let _ := dyadicBase_numberField z a hz ha
    ∀ (v : HeightOneSpectrum (𝓞 (dyadicBaseField z a))) [v.asIdeal.LiesOver dyadicPrime],
      (Valued.v : Valuation (v.adicCompletion (dyadicBaseField z a)) ℤᵐ⁰) 2 = exp (-4:ℤ) ∧
      Function.Surjective (Valued.v : v.adicCompletion (dyadicBaseField z a) → ℤᵐ⁰) ∧
      ∀ x : ℚ_[2], ∃ r : v.adicCompletion (dyadicBaseField z a),
        r^2 = dyadicPadicEmbedding v x := by
  intro nf v hv
  let : NumberField (dyadicBaseField z a) := nf
  let := hv
  have he := (dyadicBase_ef z a hz ha v hv).1
  obtain ⟨hTwo,hSurj⟩ := dyadic_completion_scale v he
  let Z := algebraMap ℚ⟮z⟯ (dyadicBaseField z a) (IntermediateField.AdjoinSimple.gen ℚ z)
  let A := IntermediateField.AdjoinSimple.gen ℚ⟮z⟯ a
  have hZ : Z^4 = -1 := by
    apply (dyadicBaseField z a).subtype.injective
    simpa [Z] using hz
  have hA : A^2-A-1=0 := by
    apply (dyadicBaseField z a).subtype.injective
    change a^2-a-1=0
    exact ha
  exact ⟨hTwo,hSurj,dyadic_completion_contains_padic_roots v Z A hZ hA⟩

#print axioms StrongRudin.Numeric.dyadicBase_completion_ready

end
end StrongRudin.Numeric
