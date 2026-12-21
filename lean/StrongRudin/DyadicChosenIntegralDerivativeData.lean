import StrongRudin.DyadicSelectedBottomBound
import StrongRudin.DyadicSelectedUnramifiedFirst
import StrongRudin.DyadicSelectedScalarJet

namespace StrongRudin.Numeric.Concrete
open StrongRudin.FixedPivot IsDedekindDomain FontaineSource WithZero
open scoped NumberField IntermediateField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
  [Algebra K F] [IsScalarTower ℚ K F]
variable (u : HeightOneSpectrum (𝓞 K)) (v : NumberField.FinitePlace F)
  [u.asIdeal.LiesOver dyadicPrime] [v.maximalIdeal.asIdeal.LiesOver u.asIdeal]

local instance chosenIntegralAmbientPrime (v : NumberField.FinitePlace F) :
    Fact (ActualCompletion.prime v).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

attribute [local instance] baseAlgebra
local notation "L₀" => Bottom u
local notation "L" => Ambient v.maximalIdeal
local notation "T(" t₁ "," t₂ ")" => Selected (v:=u) t₁ t₂
local notation "W(" t₁ "," t₂ ")" => selectedV (v:=u) t₁ t₂
local notation "A" => ActualCompletion.pQ v
local notation "r" => ram u v.maximalIdeal

/-- Both integral expansions and the bound on the coefficients in the
unramified ring refer to a single selected tower and uniformizer. -/
def ChosenDyadicIntegralDerivativeData {t₁ t₂ : L} [Algebra A T(t₁,t₂)]
    (J : LocalJet v T(t₁,t₂)) : Prop :=
    ∃ (b : (W(t₁,t₂)).valuationSubring),
      let U := L₀⟮(b:T(t₁,t₂))⟯
      ∃ (VU : Valuation U ℤᵐ⁰) (VT : Valuation T(t₁,t₂) ℤᵐ⁰)
        (π : T(t₁,t₂)) (d e : ℕ),
      0 < d ∧ 0 < e ∧ e ≤ 16 ∧ r = d*e ∧
      (∀ x : T(t₁,t₂), W(t₁,t₂) x = VT x^d) ∧
      (∀ a : U, W(t₁,t₂) (algebraMap U T(t₁,t₂) a) = VU a^r) ∧
      (∀ a : U, VT (algebraMap U T(t₁,t₂) a) = VU a^e) ∧ VT π = exp (-1:ℤ) ∧
      (minpoly U π).natDegree = e ∧
      VU ((minpoly U π).coeff 0) = exp (-1:ℤ) ∧
      (∀ i < e, VU ((minpoly U π).coeff i) < 1) ∧
      (∀ x : (W(t₁,t₂)).valuationSubring, ∃! c : Fin e → VU.valuationSubring,
        (x:T(t₁,t₂)) = ∑ i, algebraMap U T(t₁,t₂) (c i:U) * π^i.val) ∧
      ∀ (a : VU.valuationSubring) (δ : ActualCompletion.pC v),
        J.IsFirst ((a:U):T(t₁,t₂)) δ → ‖δ‖ ≤ 4

/-- Choose the integral tower once. The unramified bound concerns the
same coefficients as the expansion in powers of the ramified generator. -/
theorem chosen_dyadic_integral_derivative_data
    (hp : ActualCompletion.prime v = 2) (hf : u.asIdeal.inertiaDeg ℤ = 2)
    (hbase : bottomV (v:=u) 2 = WithZero.exp (-4:ℤ))
    {ζ α : L₀} (hz : ζ^4 = -1) (ha : α^2-α-1 = 0)
    {t₁ t₂ z₂ : L} (data : DyadicActualRatioTower (K:=L₀) t₁ t₂ z₂) :
    letI : Algebra A L₀ := dyadicBottomScalarAlgebra u v hp
    ∀ [Algebra A T(t₁,t₂)]
      (J : LocalJet v T(t₁,t₂))
      (_hJ : ∀ x, J.emb x = selectedToCp u v t₁ t₂ x)
      (i₀ : L₀ →ₐ[A] T(t₁,t₂))
      (_hi₀ : ∀ a : L₀, i₀ a = algebraMap L₀ T(t₁,t₂) a),
    ChosenDyadicIntegralDerivativeData u v J := by
  let : Algebra A L₀ := dyadicBottomScalarAlgebra u v hp
  intro _ J hJ i₀ hi₀
  obtain ⟨Q,b,_,hroot,hunit,_,_,powers⟩ := selectedIntegralPowers hbase data
  obtain ⟨VU,VT,π,d,e,hd,he,h16,hde,hVT,hU,hTU,hπ,hdeg,hconst,hother,hspan,hpowers⟩ :=
    powers
  unfold ChosenDyadicIntegralDerivativeData
  refine ⟨b,VU,VT,π,d,e,hd,he,h16,hde,hVT,hU,hTU,hπ,hdeg,hconst,hother,hspan,?_⟩
  intro a δ hδ
  exact selected_unramified_first_from_bottom u v J hJ i₀ hi₀
    (dyadicBottom_bound_on_selected u v hp hf hbase hz ha J hJ i₀ hi₀)
    b Q ⟨hroot,hunit⟩ VU hpowers a hδ

/-- The same integral tower bound for the actual restriction of the
canonical ambient jet, with no supplied scalar maps or local jet. -/
theorem canonical_chosen_dyadic_integral_derivative_data
    (hp : ActualCompletion.prime v = 2) (hf : u.asIdeal.inertiaDeg ℤ = 2)
    (hbase : bottomV (v:=u) 2 = WithZero.exp (-4:ℤ))
    {ζ α : L₀} (hz : ζ^4 = -1) (ha : α^2-α-1 = 0)
    {t₁ t₂ z₂ : L} (data : DyadicActualRatioTower (K:=L₀) t₁ t₂ z₂) :
    letI : Algebra A T(t₁,t₂) := dyadicSelectedScalarAlgebra u v hp t₁ t₂
    ChosenDyadicIntegralDerivativeData u v (canonicalDyadicSelectedJet u v hp t₁ t₂) := by
  let : Algebra A T(t₁,t₂) := dyadicSelectedScalarAlgebra u v hp t₁ t₂
  exact chosen_dyadic_integral_derivative_data u v hp hf hbase hz ha data
    (canonicalDyadicSelectedJet u v hp t₁ t₂)
    (canonicalDyadicSelectedJet_emb_apply u v hp t₁ t₂)
    (dyadicBottomIntoSelected u v hp t₁ t₂)
    (dyadicBottomIntoSelected_apply u v hp t₁ t₂)

#print axioms StrongRudin.Numeric.Concrete.canonical_chosen_dyadic_integral_derivative_data

end
end StrongRudin.Numeric.Concrete

#print axioms StrongRudin.Numeric.Concrete.chosen_dyadic_integral_derivative_data
