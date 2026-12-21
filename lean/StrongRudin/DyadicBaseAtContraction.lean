import StrongRudin.DyadicContractedPlace
import StrongRudin.DyadicSelectedResidueLift

namespace StrongRudin.Numeric.Concrete
open StrongRudin.FixedPivot IsDedekindDomain WithZero
open scoped NumberField IntermediateField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
attribute [local instance] baseAlgebra

/-- Calibration and named generators in the completed contraction of a
specific common-field dyadic place. Both generators map to the specified
global roots; the proof does not choose conjugates anew. -/
theorem dyadic_base_at_finite_place
    (ζ α : F) (hζ : ζ^4 = -1) (hα : α^2-α-1 = 0)
    (w : NumberField.FinitePlace F) (hw : ActualCompletion.prime w = 2) :
    let K := dyadicBaseField ζ α
    letI : NumberField K := dyadicBase_numberField ζ α hζ hα
    let u := contractFinitePlace (K:=K) w
    letI : w.maximalIdeal.asIdeal.LiesOver u.asIdeal := finitePlace_liesOver_contraction (K:=K) w
    let L₀ := Bottom u
    let L := Ambient w.maximalIdeal
    u.asIdeal.ramificationIdx ℤ = 4 ∧ u.asIdeal.inertiaDeg ℤ = 2 ∧
      bottomV (v:=u) (2:L₀) = WithZero.exp (-4:ℤ) ∧
      ∃ ζ₀ α₀ : L₀, ζ₀^4 = -1 ∧ α₀^2-α₀-1=0 ∧
        algebraMap L₀ L ζ₀ = algebraMap F L ζ ∧
        algebraMap L₀ L α₀ = algebraMap F L α := by
  let K := dyadicBaseField ζ α
  let : NumberField K := dyadicBase_numberField ζ α hζ hα
  let u := contractFinitePlace (K:=K) w
  let : w.maximalIdeal.asIdeal.LiesOver u.asIdeal := finitePlace_liesOver_contraction (K:=K) w
  let hu₂ := contraction_liesOver_dyadic (K:=K) w hw
  let : u.asIdeal.LiesOver dyadicPrime := hu₂
  let L₀ := Bottom u
  let L := Ambient w.maximalIdeal
  let ζ₀ : L₀ := algebraMap K L₀ (dyadicZetaInBase ζ α)
  let α₀ : L₀ := algebraMap K L₀ (dyadicAlphaInBase ζ α)
  have he := dyadicBase_ef ζ α hζ hα u hu₂
  have htwo := (dyadicBase_completion_ready ζ α hζ hα u).1
  refine ⟨he.1,he.2,htwo,ζ₀,α₀,?_,?_,?_,?_⟩
  · have hz := congrArg (algebraMap K L₀) (dyadicZetaInBase_pow ζ α hζ)
    simpa only [ζ₀,map_pow,map_neg,map_one] using hz
  · have ha := congrArg (algebraMap K L₀) (dyadicAlphaInBase_polynomial ζ α hα)
    simpa only [α₀,map_pow,map_sub,map_one,map_zero] using ha
  · change ActualCompletion.completedMap (K:=K) (L:=F) u w.maximalIdeal
      (algebraMap K L₀ (dyadicZetaInBase ζ α)) = algebraMap F L ζ
    rw [ActualCompletion.completedMap_algebraMap,dyadicZetaInBase_algebraMap]
  · change ActualCompletion.completedMap (K:=K) (L:=F) u w.maximalIdeal
      (algebraMap K L₀ (dyadicAlphaInBase ζ α)) = algebraMap F L α
    rw [ActualCompletion.completedMap_algebraMap,dyadicAlphaInBase_algebraMap]

end
end StrongRudin.Numeric.Concrete

#print axioms StrongRudin.Numeric.Concrete.dyadic_base_at_finite_place
