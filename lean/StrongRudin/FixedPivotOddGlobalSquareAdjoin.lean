import StrongRudin.FixedPivotGlobalSimpleAdjoin

namespace StrongRudin.FixedPivot.OddLeafRamification
open ActualCompletion IsDedekindDomain WithZero
open scoped NumberField IntermediateField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- Exact index for a square-root adjunction in the single common
number field, at the two actual compatible contracted places. The
integer raw exponent is an explicit premise. -/
theorem globalSquareAdjoin_index_of_raw
    (v : NumberField.FinitePlace F) (odd : prime v ≠ 2)
    (K : IntermediateField ℚ F) (a : K) (ha : a ≠ 0)
    (t : F) (ht : t^2 = algebraMap K F a) (raw : ℤ) :
    letI : NumberField K := NumberField.of_intermediateField K
    let M := globalSimpleAdjoin K t
    letI : NumberField M := NumberField.of_intermediateField M
    letI : Algebra K M := globalSimpleAdjoinAlgebra K t
    let u := restrictedPlace (K:=K) v
    let w := restrictedPlace (K:=M) v
    ∀ (_hraw : -(u.maximalIdeal.valuation K a).log = raw),
    w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) = (if (2:ℤ) ∣ raw then 1 else 2) ∧
      NumberFieldWeights.e w =
        NumberFieldWeights.e u * (if (2:ℤ) ∣ raw then 1 else 2) := by
  let : NumberField K := NumberField.of_intermediateField K
  let M := globalSimpleAdjoin K t
  let : NumberField M := NumberField.of_intermediateField M
  let : Algebra K M := globalSimpleAdjoinAlgebra K t
  let : IsScalarTower K M F := globalSimpleAdjoinTower K t
  let u := restrictedPlace (K:=K) v
  let w := restrictedPlace (K:=M) v
  let : w.maximalIdeal.asIdeal.LiesOver u.maximalIdeal.asIdeal :=
    restrictedPlace_tower_liesOver (K:=K) (M:=M) v
  change (-(u.maximalIdeal.valuation K a).log = raw) →
    w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) = (if (2:ℤ) ∣ raw then 1 else 2) ∧
      NumberFieldWeights.e w =
        NumberFieldWeights.e u * (if (2:ℤ) ∣ raw then 1 else 2)
  intro hraw
  let b : M := globalSimpleAdjoin_gen K t
  have bimg : algebraMap M F b = t := globalSimpleAdjoin_gen_eq K t
  have hpow : b^2 = algebraMap K M a := by
    apply (algebraMap M F).injective
    rw [map_pow,bimg,← IsScalarTower.algebraMap_apply K M F,ht]
  have hgen : K⟮b⟯ = ⊤ := globalSimpleAdjoin_monogenic K t
  have hrel := StrongRudin.oddActualSquareIndex u.maximalIdeal w.maximalIdeal
    (restrictedPlace_four_not_mem (K:=K) v odd) a ha b hpow hgen
  rw [hraw] at hrel
  refine ⟨hrel,?_⟩
  rw [restrictedPlace_abs_index_tower (K:=K) (M:=M) v,hrel]

/-- At integer normalized order m, the supplied compatibility is
raw = e*m. The new absolute index is unchanged when e*m is even and
doubles otherwise. This statement uses no integrality-of-order
claim about an arbitrary radical or choice of prime. -/
theorem globalSquareAdjoin_absIndex_of_raw_scale
    (v : NumberField.FinitePlace F) (odd : prime v ≠ 2)
    (K : IntermediateField ℚ F) (a : K) (ha : a ≠ 0)
    (t : F) (ht : t^2 = algebraMap K F a) (m : ℤ) :
    letI : NumberField K := NumberField.of_intermediateField K
    let M := globalSimpleAdjoin K t
    letI : NumberField M := NumberField.of_intermediateField M
    let u := restrictedPlace (K:=K) v
    let w := restrictedPlace (K:=M) v
    let e := NumberFieldWeights.e u
    ∀ (_hraw : -(u.maximalIdeal.valuation K a).log = (e:ℤ)*m),
    NumberFieldWeights.e w = e * (if (2:ℤ) ∣ (e:ℤ)*m then 1 else 2) := by
  let : NumberField K := NumberField.of_intermediateField K
  let M := globalSimpleAdjoin K t
  let : NumberField M := NumberField.of_intermediateField M
  let u := restrictedPlace (K:=K) v
  let w := restrictedPlace (K:=M) v
  let e := NumberFieldWeights.e u
  change (-(u.maximalIdeal.valuation K a).log = (e:ℤ)*m) →
    NumberFieldWeights.e w = e * (if (2:ℤ) ∣ (e:ℤ)*m then 1 else 2)
  intro hraw
  exact (globalSquareAdjoin_index_of_raw v odd K a ha t ht ((e:ℤ)*m) hraw).2

end
end StrongRudin.FixedPivot.OddLeafRamification

#print axioms StrongRudin.FixedPivot.OddLeafRamification.globalSquareAdjoin_index_of_raw
#print axioms StrongRudin.FixedPivot.OddLeafRamification.globalSquareAdjoin_absIndex_of_raw_scale
