import StrongRudin.DyadicSelectedIntegralFirstBound
import StrongRudin.FixedPivotActualBaseSlot

namespace StrongRudin.Numeric.Concrete
open StrongRudin.FixedPivot IsDedekindDomain FontaineSource WithZero
open scoped NumberField IntermediateField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
  [Algebra K F] [IsScalarTower ℚ K F]
variable (u : HeightOneSpectrum (𝓞 K)) (v : NumberField.FinitePlace F)
  [u.asIdeal.LiesOver dyadicPrime] [v.maximalIdeal.asIdeal.LiesOver u.asIdeal]

local instance orientedRatioPrime (v : NumberField.FinitePlace F) :
    Fact (ActualCompletion.prime v).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

local instance orientedRatioNonunit (v : NumberField.FinitePlace F) :
    Fact (¬ IsUnit (ActualCompletion.prime v : 𝓞_ℂ_[ActualCompletion.prime v])) :=
  ⟨cpInt_prime_nonunit (ActualCompletion.prime v)⟩

attribute [local instance] baseAlgebra
local notation "L₀" => Bottom u
local notation "L" => Ambient v.maximalIdeal
local notation "T(" t₁ "," t₂ ")" => Selected (v:=u) t₁ t₂

/-- Either integral orientation of the actual second ratio uses the
selected tower, and its literal global first coefficient has the
ramified integral bound. No chosen representative is changed. -/
theorem oriented_ratio_first_bound
    (hp : ActualCompletion.prime v = 2) (hf : u.asIdeal.inertiaDeg ℤ = 2)
    (hbase : bottomV (v:=u) 2 = WithZero.exp (-4:ℤ))
    {ζ α : L₀} (hz : ζ^4 = -1) (ha : α^2-α-1 = 0)
    {t₁ z₂ : L} (t y : F)
    (data : DyadicActualRatioTower (K:=L₀) t₁ (algebraMap F L t) z₂)
    (sel : y=t ∨ y=t⁻¹) (hy : ‖ActualCompletion.inducingEmbedding v y‖ ≤ 1)
    {δ : ActualCompletion.pC v} (hδ : (actualBaseSlot v).IsFirst y δ) :
    ‖δ‖ ≤ dyadicIntegralFirstBound := by
  let t₂ := algebraMap F L t
  let T := T(t₁,t₂)
  let : Algebra (ActualCompletion.pQ v) T := dyadicSelectedScalarAlgebra u v hp t₁ t₂
  let a : T := IntermediateField.AdjoinSimple.gen L₀⟮t₁⟯ t₂
  have same : algebraMap T L a = t₂ := rfl
  obtain ⟨b, hb⟩ : ∃ b : T, algebraMap T L b = algebraMap F L y := by
    rcases sel with h | h
    · exact ⟨a,by rw [h]; exact same⟩
    · exact ⟨a⁻¹,by rw [h,map_inv₀,same,map_inv₀]⟩
  have hbCp : selectedToCp u v t₁ t₂ b = ActualCompletion.inducingEmbedding v y :=
    selectedToCp_matches_global u v t₁ t₂ b y hb
  have hbInt : selectedV (v:=u) t₁ t₂ b ≤ 1 :=
    (selectedToCp_norm_le_one_iff u v t₁ t₂ b).mp (hbCp.symm ▸ hy)
  have hbδ : (canonicalDyadicSelectedJet u v hp t₁ t₂).IsFirst b δ :=
    (canonicalDyadicSelectedJet_first_iff_global u v hp t₁ t₂ b y hb δ).mpr hδ
  exact selected_integral_first_bound u v hp hf hbase hz ha data ⟨b,hbInt⟩ hbδ

end
end StrongRudin.Numeric.Concrete

#print axioms StrongRudin.Numeric.Concrete.oriented_ratio_first_bound
