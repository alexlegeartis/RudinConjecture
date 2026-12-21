import StrongRudin.DyadicUnramifiedFirstCoefficients
import StrongRudin.DyadicSelectedIntegralPowers
import StrongRudin.DyadicCpEmbedding

namespace StrongRudin.FixedPivot.FontaineSource
open StrongRudin.Numeric FontaineBridge SpectralPaper Polynomial WithZero IsLocalRing
open scoped NumberField IntermediateField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
local notation "P[" v "]" => NumberFieldWeights.p v
local instance unramSelectedPrime (v : V F) : Fact P[v].Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local instance unramSelectedNonunit (v : V F) : Fact (¬ IsUnit (P[v] : 𝓞_ℂ_[P[v]])) :=
  ⟨cpInt_prime_nonunit P[v]⟩

section General

variable {v : V F} {E : Type*} [Field E] [Algebra ℚ_[P[v]] E]
variable (J : LocalJet v E)

/-- The unit derivative and the finite integral expansion of the chosen
Hensel lift transfer the bound to the same unramified intermediate.
The conclusion is for every admissible first coefficient. -/
theorem LocalJet.unramified_mem_bounded
    {K : Type*} [Field K] [Algebra K E]
    (V0 : Valuation K ℤᵐ⁰) (W : Valuation E ℤᵐ⁰)
    [Algebra V0.valuationSubring W.valuationSubring]
    (compat : ∀ a : V0.valuationSubring,
      (algebraMap V0.valuationSubring W.valuationSubring a : E) = algebraMap K E (a:K))
    (hNorm : ∀ t : E, W t ≤ 1 → ‖J.emb t‖ ≤ 1)
    (M : ℝ) (hM : 1 ≤ M)
    (base : ∀ a : V0.valuationSubring, algebraMap K E (a:K) ∈ J.boundedIntegers M hM)
    (b : W.valuationSubring) (Q : V0.valuationSubring[X])
    (hroot : aeval b Q = 0) (hunit : IsUnit (aeval b Q.derivative))
    (VU : Valuation K⟮(b:E)⟯ ℤᵐ⁰)
    (powers : ∀ y : VU.valuationSubring, ∃ c : Fin Q.natDegree → V0.valuationSubring,
      ((y:K⟮(b:E)⟯):E) = ∑ i, algebraMap K E (c i:K) * (b:E)^i.val)
    (x : VU.valuationSubring) :
    ((x:K⟮(b:E)⟯):E) ∈ J.boundedIntegers M hM := by
  let A := V0.valuationSubring
  let B := W.valuationSubring
  let : Algebra A E := ((algebraMap K E).comp (algebraMap A K)).toAlgebra
  let : IsScalarTower A B E := IsScalarTower.of_algebraMap_eq fun a => (compat a).symm
  let S := J.boundedIntegers M hM
  have units (t : E) (ht : W t = 1) : ‖J.emb t‖ = 1 := by
    have ht₀ : t ≠ 0 := (W.ne_zero_iff).mp (ht.trans_ne one_ne_zero)
    have hp : 0 < ‖J.emb t‖ := norm_pos_iff.mpr ((map_ne_zero J.emb).mpr ht₀)
    have he : W t⁻¹ ≤ 1 := by rw [map_inv₀,ht,inv_one]
    have hinv : ‖J.emb t‖⁻¹ ≤ 1 := by simpa only [map_inv₀,norm_inv] using hNorm t⁻¹ he
    exact le_antisymm (hNorm t ht.le) ((inv_le_one₀ hp).mp hinv)
  have hQ : aeval (b:E) Q = 0 := by
    change aeval (algebraMap B E b) Q = 0
    rw [aeval_algebraMap_apply E,hroot,map_zero]
  have hDU : ‖J.emb (aeval (b:E) Q.derivative)‖ = 1 := by
    apply units
    change W (aeval (algebraMap B E b) Q.derivative) = 1
    rw [aeval_algebraMap_apply E]
    exact (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.valuationSubring.integers W)).mp hunit
  have hb : (b:E) ∈ S :=
    J.unit_derivative_root_mem_bounded M hM (hNorm _ b.property) base Q hQ hDU
  obtain ⟨c,hc⟩ := powers x
  rw [hc]
  apply S.sum_mem
  intro i _
  exact S.mul_mem (base (c i)) (S.pow_mem hb _)

end General

section Concrete
open IsDedekindDomain

variable {K : Type*} [Field K] [NumberField K] [Algebra K F] [IsScalarTower ℚ K F]
variable (u : HeightOneSpectrum (𝓞 K)) (v : V F)
  [v.maximalIdeal.asIdeal.LiesOver u.asIdeal]

attribute [local instance] Numeric.Concrete.baseAlgebra

local notation "L₀" => Numeric.Concrete.Bottom u
local notation "L" => Numeric.Concrete.Ambient v.maximalIdeal
local notation "T(" t₁ "," t₂ ")" => Numeric.Concrete.Selected (v:=u) t₁ t₂
local notation "V₀" => Numeric.Concrete.bottomV (v:=u)
local notation "W(" t₁ "," t₂ ")" => Numeric.Concrete.selectedV (v:=u) t₁ t₂
local notation "r" => Numeric.Concrete.ram u v.maximalIdeal

/-- Concrete dyadic transfer, with the exact selected Cp embedding and
a restriction of its single local jet. The sole upstream input is the
norm-four bound on integral elements of this restriction to L₀. -/
theorem selected_unramified_first_from_bottom
    {t₁ t₂ : L} [Algebra ℚ_[P[v]] L₀] [Algebra ℚ_[P[v]] T(t₁,t₂)]
    (J : LocalJet v T(t₁,t₂))
    (hJ : ∀ x, J.emb x = Numeric.Concrete.selectedToCp u v t₁ t₂ x)
    (i₀ : L₀ →ₐ[ℚ_[P[v]]] T(t₁,t₂))
    (hi₀ : ∀ a : L₀, i₀ a = algebraMap L₀ T(t₁,t₂) a)
    (hbase : ∀ (x : (V₀).valuationSubring) (δ : CpAt v),
      (J.restrict i₀).IsFirst (x:L₀) δ → ‖δ‖ ≤ 4)
    (b : W(t₁,t₂).valuationSubring) (Q : (V₀).valuationSubring[X])
    (hHensel :
      let i := integerLocalMap V₀ W(t₁,t₂) (algebraMap L₀ T(t₁,t₂)) r
        (Numeric.Concrete.selected_valuation_pow t₁ t₂)
      let _ : Algebra (V₀).valuationSubring W(t₁,t₂).valuationSubring := i.toAlgebra
      aeval b Q = 0 ∧ IsUnit (aeval b Q.derivative))
    (VU : Valuation L₀⟮(b:T(t₁,t₂))⟯ ℤᵐ⁰)
    (powers : ∀ y : VU.valuationSubring, ∃ c : Fin Q.natDegree → (V₀).valuationSubring,
      ((y:L₀⟮(b:T(t₁,t₂))⟯):T(t₁,t₂)) =
        ∑ i, algebraMap L₀ T(t₁,t₂) (c i:L₀) * (b:T(t₁,t₂))^i.val)
    (x : VU.valuationSubring) {δ : CpAt v}
    (d : J.IsFirst ((x:L₀⟮(b:T(t₁,t₂))⟯):T(t₁,t₂)) δ) :
    ‖δ‖ ≤ 4 := by
  let T := T(t₁,t₂)
  let W := W(t₁,t₂)
  let A := (V₀).valuationSubring
  let B := W.valuationSubring
  have hw := Numeric.Concrete.selected_valuation_pow (v:=u) t₁ t₂
  let i := integerLocalMap V₀ W (algebraMap L₀ T) r hw
  let : Algebra A B := i.toAlgebra
  have hNorm (t : T) (ht : W t ≤ 1) : ‖J.emb t‖ ≤ 1 := by
    rw [hJ]
    exact (Numeric.Concrete.selectedToCp_norm_le_one_iff u v t₁ t₂ t).mpr ht
  have base (a : A) : algebraMap L₀ T (a:L₀) ∈ J.boundedIntegers 4 (by norm_num) := by
    refine ⟨hNorm _ ?_,?_⟩
    · rw [hw]
      exact pow_le_one₀ zero_le a.property
    · intro δ hd
      apply hbase a δ
      apply (J.first_restrict i₀ _ _).mpr
      rwa [hi₀]
  obtain ⟨hroot,hunit⟩ := hHensel
  exact (J.unramified_mem_bounded V₀ W (fun _ => rfl) hNorm 4 (by norm_num)
    base b Q hroot hunit VU powers x).2 _ d

end Concrete

end
end StrongRudin.FixedPivot.FontaineSource

#print axioms StrongRudin.FixedPivot.FontaineSource.LocalJet.unramified_mem_bounded
#print axioms StrongRudin.FixedPivot.FontaineSource.selected_unramified_first_from_bottom
