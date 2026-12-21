import StrongRudin.DyadicCanonicalBaseBound

namespace StrongRudin.Numeric.Concrete
open StrongRudin.FixedPivot IsDedekindDomain FontaineSource WithZero
open scoped NumberField IntermediateField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
  [Algebra K F] [IsScalarTower ℚ K F]
variable (u : HeightOneSpectrum (𝓞 K)) (v : NumberField.FinitePlace F)
  [u.asIdeal.LiesOver dyadicPrime] [v.maximalIdeal.asIdeal.LiesOver u.asIdeal]

local instance selectedBottomAmbientPrime (v : NumberField.FinitePlace F) :
    Fact (ActualCompletion.prime v).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

attribute [local instance] baseAlgebra
local notation "L₀" => Bottom u
local notation "T(" t₁ "," t₂ ")" => Selected (v:=u) t₁ t₂
local notation "P" => ActualCompletion.pQ v

/-- The bottom bound on the restriction of the very same selected jet. -/
theorem dyadicBottom_bound_on_selected (hp : ActualCompletion.prime v = 2)
    (hf : u.asIdeal.inertiaDeg ℤ = 2)
    (hbase : bottomV (v:=u) 2 = WithZero.exp (-4:ℤ))
    {ζ α : L₀} (hz : ζ^4 = -1) (ha : α^2-α-1 = 0) :
    letI : Algebra P L₀ := dyadicBottomScalarAlgebra u v hp
    ∀ {t₁ t₂ : Ambient v.maximalIdeal} [Algebra P T(t₁,t₂)]
      (J : LocalJet v T(t₁,t₂))
      (_hJ : ∀ x, J.emb x = selectedToCp u v t₁ t₂ x)
      (i₀ : L₀ →ₐ[P] T(t₁,t₂))
      (_hi₀ : ∀ a : L₀, i₀ a = algebraMap L₀ T(t₁,t₂) a)
      (a : (bottomV (v:=u)).valuationSubring) (δ : ActualCompletion.pC v),
      (J.restrict i₀).IsFirst (a:L₀) δ → ‖δ‖ ≤ 4 := by
  let : Algebra P L₀ := dyadicBottomScalarAlgebra u v hp
  intro t₁ t₂ _ J hJ i₀ hi₀ a δ hδ
  refine dyadicBottom_bound_of_emb u v hp hf hbase hz ha
    (⟨(a:L₀), a.property⟩ : u.adicCompletionIntegers K)
    (J.restrict i₀) ?_ hδ
  intro t
  change J.emb (i₀ t) = bottomToCp u v t
  rw [hJ,hi₀,selectedToCp_restrict_bottom]

end
end StrongRudin.Numeric.Concrete

#print axioms StrongRudin.Numeric.Concrete.dyadicBottom_bound_on_selected
