import StrongRudin.DyadicActualRatioTower
import StrongRudin.FixedPivotInducingEmbedding

namespace StrongRudin.Numeric.Concrete
open StrongRudin.FixedPivot IsDedekindDomain WithZero
open scoped NumberField IntermediateField
noncomputable section

section Contraction

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
  [Algebra K F] [IsScalarTower ℚ K F]

/-- Contract the *given* common-field place to the intermediate number field. -/
def contractFinitePlace (w : NumberField.FinitePlace F) : HeightOneSpectrum (𝓞 K) :=
  w.maximalIdeal.under (𝓞 K)

omit [NumberField K] [IsScalarTower ℚ K F] in
theorem finitePlace_liesOver_contraction (w : NumberField.FinitePlace F) :
    w.maximalIdeal.asIdeal.LiesOver (contractFinitePlace (K:=K) w).asIdeal :=
  ⟨rfl⟩

private theorem finitePlace_under_two (w : NumberField.FinitePlace F)
    (hw : ActualCompletion.prime w = 2) :
    w.maximalIdeal.asIdeal.under ℤ = dyadicPrime := by
  let J := GlobalFinitePlaces.contractedIdeal w
  have H : Ideal.span {((ActualCompletion.prime w:ℕ):ℤ)} = J :=
    (Int.span_natAbs (Submodule.IsPrincipal.generator J)).trans
      (Ideal.span_singleton_generator J)
  rw [hw] at H
  exact H.symm

omit [NumberField K] [IsScalarTower ℚ K F] in
/-- The selected contracted ideal lies over the rational ideal (2),
not merely over some unspecified prime of the rational integers. -/
theorem contraction_liesOver_dyadic (w : NumberField.FinitePlace F)
    (hw : ActualCompletion.prime w = 2) :
    (contractFinitePlace (K:=K) w).asIdeal.LiesOver dyadicPrime := by
  constructor
  change dyadicPrime = (w.maximalIdeal.asIdeal.under (𝓞 K)).under ℤ
  rw [Ideal.under_under,finitePlace_under_two w hw]

end Contraction

section GeneratedBase

variable {F : Type*} [Field F] [NumberField F]

/-- The cyclotomic generator in the actual generated dyadic subfield. -/
def dyadicZetaInBase (ζ α : F) : dyadicBaseField ζ α :=
  algebraMap ℚ⟮ζ⟯ (dyadicBaseField ζ α) (IntermediateField.AdjoinSimple.gen ℚ ζ)

/-- The integral golden-ratio generator in the actual generated field. -/
def dyadicAlphaInBase (ζ α : F) : dyadicBaseField ζ α :=
  IntermediateField.AdjoinSimple.gen ℚ⟮ζ⟯ α

@[simp] theorem dyadicZetaInBase_algebraMap (ζ α : F) :
    algebraMap (dyadicBaseField ζ α) F (dyadicZetaInBase ζ α) = ζ := rfl

@[simp] theorem dyadicAlphaInBase_algebraMap (ζ α : F) :
    algebraMap (dyadicBaseField ζ α) F (dyadicAlphaInBase ζ α) = α := rfl

theorem dyadicZetaInBase_pow (ζ α : F) (hz : ζ^4 = -1) :
    (dyadicZetaInBase ζ α)^4 = -1 := by
  apply (algebraMap (dyadicBaseField ζ α) F).injective
  simpa only [map_pow,map_neg,map_one,dyadicZetaInBase_algebraMap] using hz

theorem dyadicAlphaInBase_polynomial (ζ α : F) (ha : α^2-α-1=0) :
    (dyadicAlphaInBase ζ α)^2-dyadicAlphaInBase ζ α-1=0 := by
  apply (algebraMap (dyadicBaseField ζ α) F).injective
  simpa only [map_pow,map_sub,map_one,map_zero,dyadicAlphaInBase_algebraMap] using ha

end GeneratedBase
end
end StrongRudin.Numeric.Concrete

#print axioms StrongRudin.Numeric.Concrete.finitePlace_liesOver_contraction
#print axioms StrongRudin.Numeric.Concrete.contraction_liesOver_dyadic
#print axioms StrongRudin.Numeric.Concrete.dyadicZetaInBase_pow
#print axioms StrongRudin.Numeric.Concrete.dyadicAlphaInBase_polynomial
