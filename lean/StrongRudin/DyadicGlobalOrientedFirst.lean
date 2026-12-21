import StrongRudin.DyadicBaseAtContraction
import StrongRudin.DyadicOrientedRatioFirst

namespace StrongRudin.Numeric.Concrete
open StrongRudin.FixedPivot StrongRudin.Archimedean IsDedekindDomain FontaineSource
open scoped NumberField IntermediateField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
attribute [local instance] baseAlgebra

local instance globalOrientedPrime (w : NumberField.FinitePlace F) :
    Fact (ActualCompletion.prime w).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime w⟩

local instance globalOrientedNonunit (w : NumberField.FinitePlace F) :
    Fact (¬ IsUnit (ActualCompletion.prime w : 𝓞_ℂ_[ActualCompletion.prime w])) :=
  ⟨cpInt_prime_nonunit (ActualCompletion.prime w)⟩

/-- Consume an arbitrary supplied common number field and any indicated
place of that field above 2. The compatible bottom, its calibration, and the
two-ratio tower are all constructed at this same fixed place. -/
theorem actual_global_oriented_ratio_first_bound
    (ζ α : F) (hζ : ζ^4 = -1) (hα : α^2-α-1=0)
    (w : NumberField.FinitePlace F) (hw : ActualCompletion.prime w = 2)
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0 < x i)
    (hroot : ∀ i, (x i)^2 = a+q*n i)
    (D : Lifts F n x) (p : PivotChoice) (i k : Fin 4)
    (y : F)
    (sel : y = actualDyadicRatio₂ D p i k ∨ y = (actualDyadicRatio₂ D p i k)⁻¹)
    (hy : ‖ActualCompletion.inducingEmbedding w y‖ ≤ 1)
    {δ : ActualCompletion.pC w} (hδ : (actualBaseSlot w).IsFirst y δ) :
    ‖δ‖ ≤ dyadicIntegralFirstBound := by
  let K := dyadicBaseField ζ α
  let : NumberField K := dyadicBase_numberField ζ α hζ hα
  let u := contractFinitePlace (K:=K) w
  let : w.maximalIdeal.asIdeal.LiesOver u.asIdeal := finitePlace_liesOver_contraction (K:=K) w
  let : u.asIdeal.LiesOver dyadicPrime := contraction_liesOver_dyadic (K:=K) w hw
  let L₀ := Bottom u
  let L := Ambient w.maximalIdeal
  let t₁ := algebraMap F L (actualDyadicRatio₁ D p i)
  let t₂ := actualDyadicRatio₂ D p i k
  let z₂ := algebraMap F L ((finalMark D (p,i,k)).1 / (finalMark D (p,i,k)).2)
  obtain ⟨_,hf,hbase,ζ₀,α₀,hζ₀,hα₀,_,_⟩ := dyadic_base_at_finite_place ζ α hζ hα w hw
  have H : Nonempty (DyadicActualRatioTower (K:=L₀) t₁ (algebraMap F L t₂) z₂) :=
    actualRatioTower_at_chosen_place ζ α hζ hα hn hx hroot D p i k u w.maximalIdeal
  obtain ⟨data⟩ := H
  exact oriented_ratio_first_bound u w hw hf hbase hζ₀ hα₀ t₂ y data sel hy hδ

end
end StrongRudin.Numeric.Concrete

#print axioms StrongRudin.Numeric.Concrete.actual_global_oriented_ratio_first_bound
