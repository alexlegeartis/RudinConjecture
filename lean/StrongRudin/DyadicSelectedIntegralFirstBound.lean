import StrongRudin.DyadicChosenIntegralDerivativeData
import StrongRudin.DyadicIntegralRootDerivative
import StrongRudin.DyadicRamifiedMinpolyBound

namespace StrongRudin.Numeric.Concrete
open StrongRudin.FixedPivot IsDedekindDomain FontaineSource WithZero Polynomial
open scoped NumberField IntermediateField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

/-- Uniform norm bound for a literal first coefficient of an integral
element in the actual selected dyadic ratio field. -/
def dyadicIntegralFirstBound : ℝ := 4 / Real.exp (-(271/64:ℝ)*Real.log 2)

theorem dyadicIntegralFirstBound_ge_four : 4 ≤ dyadicIntegralFirstBound := by
  unfold dyadicIntegralFirstBound
  rw [le_div_iff₀ (Real.exp_pos _)]
  have E : Real.exp (-(271/64:ℝ)*Real.log 2) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  linarith only [E]

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
  [Algebra K F] [IsScalarTower ℚ K F]
variable (u : HeightOneSpectrum (𝓞 K)) (v : NumberField.FinitePlace F)
  [u.asIdeal.LiesOver dyadicPrime] [v.maximalIdeal.asIdeal.LiesOver u.asIdeal]

local instance integralBoundAmbientPrime (v : NumberField.FinitePlace F) :
    Fact (ActualCompletion.prime v).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

attribute [local instance] baseAlgebra
local notation "L₀" => Bottom u
local notation "L" => Ambient v.maximalIdeal
local notation "T(" t₁ "," t₂ ")" => Selected (v:=u) t₁ t₂
local notation "W(" t₁ "," t₂ ")" => selectedV (v:=u) t₁ t₂
local notation "AQ" => ActualCompletion.pQ v

theorem selected_integral_first_bound
    (hp : ActualCompletion.prime v = 2) (hf : u.asIdeal.inertiaDeg ℤ = 2)
    (hbase : bottomV (v:=u) 2 = WithZero.exp (-4:ℤ))
    {ζ α : L₀} (hz : ζ^4 = -1) (ha : α^2-α-1 = 0)
    {t₁ t₂ z₂ : L} (data : DyadicActualRatioTower (K:=L₀) t₁ t₂ z₂)
    (x : (W(t₁,t₂)).valuationSubring) {δ : ActualCompletion.pC v} :
    letI : Algebra AQ T(t₁,t₂) := dyadicSelectedScalarAlgebra u v hp t₁ t₂
    (canonicalDyadicSelectedJet u v hp t₁ t₂).IsFirst (x:T(t₁,t₂)) δ →
      ‖δ‖ ≤ dyadicIntegralFirstBound := by
  let : Algebra AQ T(t₁,t₂) := dyadicSelectedScalarAlgebra u v hp t₁ t₂
  intro hδ
  let T := T(t₁,t₂)
  let J := canonicalDyadicSelectedJet u v hp t₁ t₂
  let W := W(t₁,t₂)
  have emb (y : T) : J.emb y = selectedToCp u v t₁ t₂ y :=
    canonicalDyadicSelectedJet_emb_apply u v hp t₁ t₂ y
  have hN (y : T) (h : W y ≤ 1) : ‖J.emb y‖ ≤ 1 := by
    rw [emb]
    exact (selectedToCp_norm_le_one_iff u v t₁ t₂ y).mpr h
  obtain ⟨b,VU,VT,π,d,e,_hd,he,h16,hde,hVT,hU,_hTU,hπ,hdeg,_hconst,hother,hspan,hfirst⟩ :=
    canonical_chosen_dyadic_integral_derivative_data u v hp hf hbase hz ha data
  let U := L₀⟮(b:T)⟯
  let Q := minpoly U π
  have hQdeg : Q.natDegree = e := hdeg
  have hInt : IsIntegral U π := by
    apply minpoly.ne_zero_iff.mp
    change Q ≠ 0
    intro h
    rw [h,natDegree_zero] at hQdeg
    omega
  have hmon : Q.Monic := minpoly.monic hInt
  have intP (i : ℕ) : VU (Q.coeff i) ≤ 1 := by
    rcases lt_trichotomy i e with hi | hi | hi
    · exact (hother i hi).le
    · rw [hi,← hQdeg,hmon.coeff_natDegree,map_one]
    · rw [coeff_eq_zero_of_natDegree_lt (hQdeg ▸ hi),map_zero]
      exact zero_le_one
  have inU (a : VU.valuationSubring) :
      algebraMap U T (a:U) ∈ J.boundedIntegers 4 (by norm_num) := by
    refine ⟨hN _ ?_,fun z hz' => hfirst a z hz'⟩
    rw [hU]
    exact pow_le_one₀ zero_le a.property
  have hπN : ‖J.emb π‖ ≤ 1 := by
    apply hN
    rw [hVT,hπ]
    apply pow_le_one₀ zero_le
    rw [← WithZero.exp_zero,WithZero.exp_le_exp]
    norm_num
  have H := chosen_ramified_minpoly_derivative_norm_lower u v hp hbase
    (b:T) VU VT π he hde hVT hU hπ hdeg
  have low := dyadic_ramified_derivative_uniform_norm_lower he h16 H
  rw [← emb] at low
  have Bpos : 0 ≤ dyadicIntegralFirstBound := by linarith only [dyadicIntegralFirstBound_ge_four]
  have lowProd : 4 ≤ ‖J.emb (aeval π Q.derivative)‖ * dyadicIntegralFirstBound := by
    have H' := mul_le_mul_of_nonneg_right low Bpos
    have eq : Real.exp (-(271/64:ℝ)*Real.log 2) * dyadicIntegralFirstBound = 4 := by
      unfold dyadicIntegralFirstBound
      field_simp [(Real.exp_pos (-(271/64:ℝ)*Real.log 2)).ne']
    simpa only [eq] using H'
  have bm := J.valuation_root_derivative_mem_bounded VU 4 dyadicIntegralFirstBound
    (by norm_num) dyadicIntegralFirstBound_ge_four hπN inU Q intP (minpoly.aeval U π) lowProd
  obtain ⟨c,hc,_⟩ := hspan x
  exact (J.integral_power_expansion_mem_bounded VU (by norm_num)
    dyadicIntegralFirstBound_ge_four inU bm c hc).2 δ hδ

end
end StrongRudin.Numeric.Concrete

#print axioms StrongRudin.Numeric.Concrete.dyadicIntegralFirstBound_ge_four
#print axioms StrongRudin.Numeric.Concrete.selected_integral_first_bound
