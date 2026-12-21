import StrongRudin.DyadicAffineNormalization
import StrongRudin.DyadicOrientedRatioFirst

namespace StrongRudin.Numeric.Concrete
open StrongRudin.Archimedean StrongRudin.FixedPivot IsDedekindDomain
open FontaineSource FontaineBridge WithZero
open scoped NumberField IntermediateField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
  [Algebra K F] [IsScalarTower ℚ K F]
variable (u : HeightOneSpectrum (𝓞 K)) (v : NumberField.FinitePlace F)
  [u.asIdeal.LiesOver dyadicPrime] [v.maximalIdeal.asIdeal.LiesOver u.asIdeal]

local instance pointwiseAffinePrime (v : NumberField.FinitePlace F) :
    Fact (ActualCompletion.prime v).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local instance pointwiseAffineNonunit (v : NumberField.FinitePlace F) :
    Fact (¬ IsUnit (ActualCompletion.prime v : 𝓞_ℂ_[ActualCompletion.prime v])) :=
  ⟨cpInt_prime_nonunit (ActualCompletion.prime v)⟩

attribute [local instance] baseAlgebra
local notation "L₀" => Bottom u
local notation "L" => Ambient v.maximalIdeal
local notation "C" => ActualCompletion.pC v

/-- The exact remaining affine law, phrased solely in terms of actual
first coefficients and the three ordinary polynomial coordinate charts. -/
def CanonicalDyadicAffineDefect (v : NumberField.FinitePlace F) : Prop :=
  ∀ (y s : F) {den dy ds : ActualCompletion.pC v},
    ‖ActualCompletion.inducingEmbedding v y‖ ≤ 1 →
    ‖ActualCompletion.inducingEmbedding v s‖ ≤ 1 →
    (actualBaseSlot v).IsFirst y dy → (actualBaseSlot v).IsFirst s ds → den≠0 →
    (let t := ActualCompletion.inducingEmbedding v y
     let a := 2*(t^2+1)
     let b := (t+1)^2
     let c := ActualCompletion.inducingEmbedding v s
     (den=b ∧ c=a/b) ∨ (den=a ∧ c=b/a) ∨ (den=b ∧ c=(b-a)/b)) →
    let t := ActualCompletion.inducingEmbedding v y
    ‖den^2*ds-(4:ActualCompletion.pC v)*(t^2-1)*dy‖ ≤ 1 ∨
      ‖den^2*ds+(4:ActualCompletion.pC v)*(t^2-1)*dy‖ ≤ 1

/-- Apply the ramified bound to the actual integral choice of ratio,
then cancel the projective denominator in the actual shared derivative.
The only remaining local differential input is the literal affine law. -/
theorem pointwise_dyadic_from_ratio_bound
    (hp : ActualCompletion.prime v = 2)
    {r s : F} (hr : r≠0) (hs : s≠0)
    (hri : IsIntegral ℤ r) (hsi : IsIntegral ℤ s)
    (hz₁ : (stepPair r s).1≠0) (hz₂ : (stepPair r s).2≠0)
    (hz₃ : (stepPair r s).2-(stepPair r s).1≠0)
    (ratioBound : ∀ y : F, (y=r/s ∨ y=(r/s)⁻¹) →
      ‖ActualCompletion.inducingEmbedding v y‖≤1 →
      ∀ {δ : C}, (actualBaseSlot v).IsFirst y δ → ‖δ‖ ≤ dyadicIntegralFirstBound)
    (law : CanonicalDyadicAffineDefect v) :
    let J := fun (w : NumberField.FinitePlace F) => (actualBaseSlot w).coeffChoices.placeJet
    let z := stepPair r s;
    -(17/4:ℝ)*Real.log 2 +
      2*max ((Q F).normalized v z.1) ((Q F).normalized v z.2) ≤
      sharedDerivative J z v := by
  let J := fun (w : NumberField.FinitePlace F) => (actualBaseSlot w).coeffChoices.placeJet
  let z := stepPair r s
  let cs := NumberFieldWindow.chartT v z
  let ds := (J v).representative cs
  have hcs : cs≠0 := NumberFieldWindow.chart_parameter_ne_zero v z.1 z.2 hz₁ hz₂ hz₃
  have hcsN : ‖ActualCompletion.inducingEmbedding v cs‖≤1 :=
    spectralChart_integral J v hz₁ hz₂ hz₃
  have hds : (actualBaseSlot v).IsFirst cs ds := (J v).valid cs hcs hcsN
  obtain ⟨t,den,ht,hden,hdenI,orient,hsize,shape⟩ :=
    dyadic_oriented_chart v hr hs hri hsi hz₁ hz₂ hp
  have choice : ∃ y : F, (y=r/s ∨ y=(r/s)⁻¹) ∧ t=ActualCompletion.inducingEmbedding v y := by
    rcases orient with h | h
    · exact ⟨r/s,Or.inl rfl,h⟩
    · exact ⟨s/r,Or.inr (by rw [inv_div]),h⟩
  obtain ⟨y,hy,he⟩ := choice
  have hyN : ‖ActualCompletion.inducingEmbedding v y‖≤1 := he ▸ ht
  obtain ⟨dy,hdy⟩ := (actualBaseSlot v).first_exists y hyN
  have db : ‖dy‖≤dyadicIntegralFirstBound :=
    ratioBound y hy hyN hdy
  have cost : ‖den‖^2*‖ds‖ ≤ Real.exp ((271/64:ℝ)*Real.log 2) := by
    rcases law y cs hyN hcsN hdy hds hden (by simpa only [he] using shape) with h|h
    · exact dyadic_affine_norm_cost v hp hyN db h
    · exact dyadic_affine_norm_cost v hp hyN (by simpa only [norm_neg] using db : ‖-dy‖ ≤ _) (by
        simpa only [mul_neg,sub_neg_eq_add] using h)
  exact dyadic_shared_derivative_of_affine_norm J v z hp hden hdenI hsize cost

end
end StrongRudin.Numeric.Concrete

#print axioms StrongRudin.Numeric.Concrete.pointwise_dyadic_from_ratio_bound
