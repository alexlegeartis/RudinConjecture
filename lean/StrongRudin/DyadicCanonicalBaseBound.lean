import StrongRudin.DyadicBaseFirstCoefficients
import StrongRudin.DyadicScalarLocalJet

namespace StrongRudin.Numeric.Concrete
open StrongRudin.FixedPivot IsDedekindDomain FontaineSource WithZero
open scoped NumberField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
  [Algebra K F] [IsScalarTower ℚ K F]
variable (v : HeightOneSpectrum (𝓞 K)) (w : NumberField.FinitePlace F)
  [v.asIdeal.LiesOver dyadicPrime] [w.maximalIdeal.asIdeal.LiesOver v.asIdeal]

local instance canonicalBaseAmbientPrime (w : NumberField.FinitePlace F) :
    Fact (ActualCompletion.prime w).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime w⟩

theorem canonicalDyadicBottom_bound (hp : ActualCompletion.prime w = 2)
    (hf : v.asIdeal.inertiaDeg ℤ = 2)
    (hbase : bottomV (v:=v) 2 = WithZero.exp (-4:ℤ))
    {ζ α : Bottom v} (hz : ζ^4 = -1) (ha : α^2-α-1 = 0)
    (a : v.adicCompletionIntegers K) {δ : ActualCompletion.pC w} :
    letI : Algebra (ActualCompletion.pQ w) (Bottom v) := dyadicBottomScalarAlgebra v w hp
    (canonicalDyadicBottomJet v w hp).IsFirst (a : Bottom v) δ → ‖δ‖ ≤ 4 := by
  let : Algebra (ActualCompletion.pQ w) (Bottom v) := dyadicBottomScalarAlgebra v w hp
  intro hδ
  exact actual_dyadic_base_first_bound v (canonicalDyadicBottomJet v w hp) hp hf hbase
    (fun hx => bottomToCp_neglog v w hp hbase hx)
    (canonicalDyadicBottomJet_int_mem_bounded v w hp 4 (by norm_num)) hz ha a hδ

/-- The norm-four bound only needs the prescribed embedding of the bottom
field and its exact scalar map, so it also applies to a restriction of the
chosen jet on any intermediate field. -/
theorem dyadicBottom_bound_of_emb (hp : ActualCompletion.prime w = 2)
    (hf : v.asIdeal.inertiaDeg ℤ = 2)
    (hbase : bottomV (v:=v) 2 = WithZero.exp (-4:ℤ))
    {ζ α : Bottom v} (hz : ζ^4 = -1) (ha : α^2-α-1 = 0)
    (a : v.adicCompletionIntegers K) {δ : ActualCompletion.pC w} :
    letI : Algebra (ActualCompletion.pQ w) (Bottom v) := dyadicBottomScalarAlgebra v w hp
    ∀ (J : LocalJet w (Bottom v)), (∀ t, J.emb t = bottomToCp v w t) →
      J.IsFirst (a : Bottom v) δ → ‖δ‖ ≤ 4 := by
  let : Algebra (ActualCompletion.pQ w) (Bottom v) := dyadicBottomScalarAlgebra v w hp
  intro J hJ hδ
  refine actual_dyadic_base_first_bound v J hp hf hbase ?_ ?_ hz ha a hδ
  · intro x hx
    rw [hJ]
    exact bottomToCp_neglog v w hp hbase hx
  · intro c
    let c' := padicIntPrimeCongr hp.symm c
    have H := J.padicInt_mem_bounded 4 (by norm_num) c'
    change dyadicPadicEmbedding v (padicPrimeCongr hp (c':ActualCompletion.pQ w)) ∈ _ at H
    rw [padicPrimeCongr_int,padicIntPrimeCongr_comp_symm] at H
    exact H

end
end StrongRudin.Numeric.Concrete

#print axioms StrongRudin.Numeric.Concrete.canonicalDyadicBottom_bound

#print axioms StrongRudin.Numeric.Concrete.dyadicBottom_bound_of_emb
