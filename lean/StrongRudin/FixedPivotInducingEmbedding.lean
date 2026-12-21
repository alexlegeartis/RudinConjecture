import StrongRudin.FixedPivotActualCompletion

namespace StrongRudin.FixedPivot
open IsDedekindDomain WithZero Real
open scoped NumberField TensorProduct
noncomputable section

namespace ActualCompletion

/-- Continuity alone gives the weak valuation-ring preservation
needed below. It does not require the two absolute norms to have
the same normalization. -/
private theorem continuous_ringHom_maps_integral {K L : Type*}
    [NormedField K] [NormedField L] (f : K →+* L) (cf : Continuous f)
    (u : K) (hu : u ≠ 0) (hsmall : ‖u‖ < 1) {x : K} (hx : ‖x‖ ≤ 1) :
    ‖f x‖ ≤ 1 := by
  by_contra! hx'
  obtain ⟨δ,δpos,hδ⟩ := (Metric.continuousAt_iff.mp cf.continuousAt) 1 zero_lt_one
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one δpos hsmall
  let a := u^n
  have ha : ‖a‖ < δ := by simpa [a,norm_pow] using hn
  have hfa : 0 < ‖f a‖ :=
    norm_pos_iff.mpr ((map_ne_zero f).mpr (pow_ne_zero n hu))
  have hfx : 0 < ‖f x‖ := zero_lt_one.trans hx'
  obtain ⟨k,hk⟩ := exists_pow_lt_of_lt_one hfa ((inv_lt_one₀ hfx).mpr hx')
  have H : ‖a*x^k‖ < δ := by
    calc
      ‖a*x^k‖ = ‖a‖*‖x‖^k := by rw [norm_mul,norm_pow x k]
      _ ≤ ‖a‖ := mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hx)
      _ < δ := ha
  have hupper := hδ (x := a*x^k) (by rw [dist_zero_right]; exact H)
  rw [map_zero,dist_zero_right,map_mul f a (x^k),map_pow f x k,
    norm_mul (f a) (f x^k),norm_pow (f x) k] at hupper
  have hk' : 1 / ‖f x‖^k < ‖f a‖ := by
    rw [one_div,← inv_pow]
    exact hk
  have hlower := (div_lt_iff₀ (pow_pos hfx k)).mp hk'
  exact (not_lt_of_gt hupper) hlower

section FinitePlace

variable {F : Type*} [Field F] [NumberField F]
variable (v : NumberField.FinitePlace F)

abbrev prime (v : NumberField.FinitePlace F) : ℕ := NumberFieldWeights.p v

local instance primeFact (v : NumberField.FinitePlace F) : Fact (prime v).Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

abbrev pQ (v : NumberField.FinitePlace F) := ℚ_[prime v]
abbrev pC (v : NumberField.FinitePlace F) := ℂ_[prime v]
abbrev localF (v : NumberField.FinitePlace F) := v.maximalIdeal.adicCompletion F

private def basePrime : HeightOneSpectrum ℤ :=
  (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm ⟨prime v, Fact.out⟩

private theorem basePrime_span : (basePrime v).asIdeal = Ideal.span {(prime v:ℤ)} := by
  change (Ideal.span {(prime v:ℤ)}).map (Rat.IsIntegralClosure.intEquiv ℤ).symm = _
  rw [Ideal.map_span,Set.image_singleton,map_natCast]

private local instance baseLiesOver :
    v.maximalIdeal.asIdeal.LiesOver (basePrime v).asIdeal where
  over := (basePrime_span v).trans
    ((Int.span_natAbs _).trans (Ideal.span_singleton_generator _))

private def baseEquiv : pQ v ≃A[ℚ] (basePrime v).adicCompletion ℚ :=
  Padic.adicCompletionEquiv ℤ ⟨prime v, Fact.out⟩

/-- The genuine Qp algebra map into the adic completion at v, without
a chosen algebra or continuity premise. -/
def padicBaseHom : pQ v →+* localF v :=
  (completedMap (basePrime v) v.maximalIdeal).comp (baseEquiv v).toAlgEquiv.toRingHom

theorem padicBaseHom_continuous : Continuous (padicBaseHom v) :=
  (completedMap_continuous (K := ℚ) (L := F) (basePrime v) v.maximalIdeal).comp
    (baseEquiv v).continuous_toFun

scoped instance padicLocalAlgebra : Algebra (pQ v) (localF v) := (padicBaseHom v).toAlgebra

set_option maxHeartbeats 800000 in
private theorem padicBaseHom_rat (x : ℚ) :
    padicBaseHom v (algebraMap ℚ (pQ v) x) = algebraMap ℚ (localF v) x := by
  change completedMap (K := ℚ) (L := F) (basePrime v) v.maximalIdeal
    ((baseEquiv v).toAlgEquiv (algebraMap ℚ (pQ v) x)) = _
  rw [AlgEquiv.commutes,completedMap_algebraMap]
  exact (IsScalarTower.algebraMap_apply ℚ F (localF v) x).symm

scoped instance padicLocalTower : IsScalarTower ℚ (pQ v) (localF v) :=
  IsScalarTower.of_algebraMap_eq (fun x => (padicBaseHom_rat v x).symm)

scoped instance padicLocalContinuousSMul : ContinuousSMul (pQ v) (localF v) where
  continuous_smul := by
    simp_rw [Algebra.smul_def,RingHom.algebraMap_toAlgebra]
    exact ((padicBaseHom_continuous v).comp continuous_fst).mul continuous_snd

/-- The actual completion at v is a finite extension of Qp. This
local-dimensional finiteness is obtained from the dense global field
inside the finite-dimensional Qp-span of its basis. -/
scoped instance padicLocalFinite : Module.Finite (pQ v) (localF v) := by
  let Φ : (pQ v ⊗[ℚ] F) →ₗ[pQ v] localF v :=
    (Algebra.TensorProduct.lift (Algebra.algHom (pQ v) (pQ v) (localF v))
      (Algebra.algHom ℚ F (localF v)) (fun _ _ => mul_comm ..)).toLinearMap
  have h_dense : DenseRange Φ := by
    apply (v.maximalIdeal.denseRange_algebraMap F).mono
    rintro _ ⟨l,rfl⟩
    exact ⟨1 ⊗ₜ l, by simp [Φ,Algebra.algHom]⟩
  exact .of_surjective Φ (by
    rw [← Set.range_eq_univ,← Φ.coe_range,← Φ.range.closed_of_finiteDimensional.closure_eq]
    exact h_dense.closure_range)

private def completionEmbedding : localF v →ₐ[pQ v] pC v :=
  let _ : Algebra.IsAlgebraic (pQ v) (localF v) :=
    Algebra.IsAlgebraic.of_finite (pQ v) (localF v)
  IsAlgClosed.lift

private theorem completionEmbedding_continuous : Continuous (completionEmbedding v) :=
  (completionEmbedding v).toLinearMap.continuous_of_finiteDimensional

/-- Actual inducing embedding F → Cp selected through the specific
completed field at v. -/
def inducingEmbedding : F →+* pC v :=
  (completionEmbedding v).toRingHom.comp (algebraMap F (localF v))

theorem inducingEmbedding_unitTest :
    ActualPadicChart.UnitTest (prime v) v (inducingEmbedding v) := by
  apply ActualPadicChart.unitTest_of_preserves_integral (prime v) v (inducingEmbedding v)
  intro x hx h0
  let u := (algebraMap F (localF v)) (prime v:F)
  have up : (prime v:F) ≠ 0 := by exact_mod_cast (Fact.out : (prime v).Prime).ne_zero
  have u0 : u ≠ 0 := (map_ne_zero _).mpr up
  have un : ‖u‖ < 1 := by
    change ‖NumberField.FinitePlace.embedding v.maximalIdeal (prime v:F)‖ < 1
    rw [v.norm_embedding_eq]
    exact (GlobalFinitePlaces.ofNumberField F).prime_lt_one v
  have xn : ‖(algebraMap F (localF v)) x‖ ≤ 1 := by
    change ‖NumberField.FinitePlace.embedding v.maximalIdeal x‖ ≤ 1
    rw [v.norm_embedding_eq]
    have xpos : 0 < v x := NumberField.FinitePlace.pos_iff.mpr h0
    apply (Real.log_le_log_iff xpos (by norm_num)).mp
    rw [Real.log_one,NumberFieldWeights.log_eq_raw_exponent v h0]
    have lp := (GlobalFinitePlaces.ofNumberField F).prime_log_pos v
    change 0 < log (prime v:ℝ) at lp
    have hxr : 0 ≤ (rawExponent (v.maximalIdeal.valuation F) x:ℝ) := by exact_mod_cast hx
    exact mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hxr) (by positivity)) lp.le
  exact continuous_ringHom_maps_integral (completionEmbedding v).toRingHom
    (completionEmbedding_continuous v) u u0 un xn

/-- Each genuine finite place has an inducing embedding into the actual
Mathlib Cp with the exact log, not just some equivalent normalization. -/
theorem inducingEmbedding_normalized {x : F} (hx : x≠0) :
    log ‖inducingEmbedding v x‖ = (GlobalFinitePlaces.ofNumberField F).normalized v x :=
  ActualPadicChart.normalized_log_eq_of_unit_test (prime v) v rfl _
    (inducingEmbedding_unitTest v) hx

end FinitePlace
end ActualCompletion
end
end StrongRudin.FixedPivot

#print axioms StrongRudin.FixedPivot.ActualCompletion.padicLocalFinite
#print axioms StrongRudin.FixedPivot.ActualCompletion.inducingEmbedding_normalized
