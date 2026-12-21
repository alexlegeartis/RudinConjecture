import StrongRudin.FixedPivotNumberFieldPlaces
import StrongRudin.FixedPivotFinitePrime
import Mathlib.RingTheory.RamificationInertia.Basic

namespace StrongRudin.FixedPivot
open Real Finset IsDedekindDomain WithZero
open scoped NumberField
noncomputable section

namespace NumberFieldWeights

variable {F : Type*} [Field F] [NumberField F]

abbrev p (v : NumberField.FinitePlace F) : ℕ := GlobalFinitePlaces.rationalPrime v

abbrev e (v : NumberField.FinitePlace F) : ℕ := v.maximalIdeal.asIdeal.ramificationIdx ℤ
abbrev f (v : NumberField.FinitePlace F) : ℕ := v.maximalIdeal.asIdeal.inertiaDeg ℤ

private theorem liesOver_prime (v : NumberField.FinitePlace F) :
    v.maximalIdeal.asIdeal.LiesOver (Ideal.span {(p v : ℤ)}) := by
  exact ⟨(Int.span_natAbs _).trans (Ideal.span_singleton_generator _)⟩

private theorem span_prime_ne_zero (v : NumberField.FinitePlace F) :
    Ideal.span {(p v : ℤ)} ≠ ⊥ := by
  simpa using (GlobalFinitePlaces.rationalPrime_prime v).ne_zero

theorem e_pos (v : NumberField.FinitePlace F) : 0 < e v := by
  let _ := v.maximalIdeal.isPrime
  let _ := liesOver_prime v
  have h := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver
    v.maximalIdeal.asIdeal (span_prime_ne_zero v)
  rw [Ideal.ramificationIdx'_eq_ramificationIdx' _ _
    (Ideal.map_ne_bot_of_ne_bot (span_prime_ne_zero v))] at h
  exact Nat.pos_of_ne_zero h

theorem f_pos (v : NumberField.FinitePlace F) : 0 < f v := by
  let _ := v.maximalIdeal.isPrime
  exact Ideal.inertiaDeg_pos v.maximalIdeal.asIdeal ℤ

theorem absNorm_eq (v : NumberField.FinitePlace F) :
    v.maximalIdeal.asIdeal.absNorm = (p v)^f v := by
  let _ := v.maximalIdeal.isPrime
  let _ := liesOver_prime v
  exact (Ideal.pow_inertiaDeg (p v) v.maximalIdeal.asIdeal).symm

private theorem norm_at_prime (v : NumberField.FinitePlace F) :
    v (p v:F) * ((p v:ℝ)^f v)^e v = 1 := by
  let _ := v.maximalIdeal.isPrime
  let _ := liesOver_prime v
  have he := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity
      (Ideal.span {(p v:ℤ)}) v.maximalIdeal.asIdeal
      (Ideal.map_ne_bot_of_ne_bot (span_prime_ne_zero v))
  rw [Ideal.map_span,Set.image_singleton,map_natCast] at he
  have vp := v.apply_mul_absNorm_pow_eq_one
    (x := (p v:𝓞 F)) (by exact_mod_cast (GlobalFinitePlaces.rationalPrime_prime v).ne_zero)
  rw [absNorm_eq, Nat.cast_pow, ← he] at vp
  simpa only [map_natCast] using vp

theorem log_at_prime (v : NumberField.FinitePlace F) :
    log (v (p v:F)) = -(e v:ℝ)*f v*log (p v:ℝ) := by
  have hp : 0 < (p v:ℝ) := by exact_mod_cast (GlobalFinitePlaces.rationalPrime_prime v).pos
  have hv : 0 < v (p v:F) := NumberField.FinitePlace.pos_iff.mpr
    (by exact_mod_cast (GlobalFinitePlaces.rationalPrime_prime v).ne_zero)
  have H := congrArg log (norm_at_prime v)
  rw [log_mul hv.ne' (by positivity),log_pow,log_pow,log_one] at H
  linarith only [H,show (-(e v:ℝ)*f v*log (p v:ℝ)) =
    -((e v:ℝ)*(f v*log (p v:ℝ))) by ring]

/-- Exact identification with absolute arithmetic degree weight ef/[F:Q].
This is not a relative completion degree. -/
theorem mass_eq_absolute_ef (v : NumberField.FinitePlace F) :
    (GlobalFinitePlaces.ofNumberField F).mass v =
      ((e v:ℝ)*f v)/(Module.finrank ℚ F:ℝ) := by
  change -log (v (p v:F))/((Module.finrank ℚ F:ℝ)*log (p v:ℝ)) = _
  rw [log_at_prime]
  have D : (Module.finrank ℚ F:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have lp := ((GlobalFinitePlaces.ofNumberField F).prime_log_pos v).ne'
  change log (p v:ℝ) ≠ 0 at lp
  field_simp [D,lp]

/-- The original Mathlib finite-place norm is defined by its discrete
valuation with base equal to the residue field cardinality. -/
theorem log_eq_raw_exponent (v : NumberField.FinitePlace F) {y : F} (hy : y ≠ 0) :
    log (v y) = -(rawExponent (v.maximalIdeal.valuation F) y : ℝ) *
      (f v:ℝ) * log (p v:ℝ) := by
  have hy' : v.maximalIdeal.valuation F y ≠ 0 :=
    (v.maximalIdeal.valuation F).ne_zero_iff.mpr hy
  rw [← v.norm_embedding_eq,NumberField.FinitePlace.norm_embedding']
  unfold rawExponent
  conv_lhs => rw [← WithZero.exp_log hy']
  rw [WithZeroMulInt.toNNReal_neg_apply _ (by simp),NNReal.coe_zpow]
  simp only [WithZero.exp,WithZero.unzero_coe]
  simp only [log_zpow,absNorm_eq,Nat.cast_pow,NNReal.coe_pow,NNReal.coe_natCast,log_pow,
    Int.cast_neg,neg_neg]
  change (((v.maximalIdeal.valuation F y).log:ℤ):ℝ)*((f v:ℝ)*log (p v:ℝ)) =
    (((v.maximalIdeal.valuation F y).log:ℤ):ℝ)*(f v:ℝ)*log (p v:ℝ)
  ring

/-- The normalized p-adic exponent really is the valuation divided
by e, with log p scaling; no inertia factor survives in a local chart. -/
theorem normalized_eq_raw_exponent (v : NumberField.FinitePlace F) {y : F} (hy : y ≠ 0) :
    (GlobalFinitePlaces.ofNumberField F).normalized v y =
      -(rawExponent (v.maximalIdeal.valuation F) y : ℝ)/(e v:ℝ)*log (p v:ℝ) := by
  change (-log (p v:ℝ) / log (v (p v:F)))*log (v y) = _
  rw [log_at_prime,log_eq_raw_exponent v hy]
  have ep : (e v:ℝ) ≠ 0 := by exact_mod_cast (e_pos v).ne'
  have fp : (f v:ℝ) ≠ 0 := by exact_mod_cast (f_pos v).ne'
  have lp := ((GlobalFinitePlaces.ofNumberField F).prime_log_pos v).ne'
  change log (p v:ℝ) ≠ 0 at lp
  field_simp [ep,fp,lp]


section Tower

variable {K : Type*} [Field K] [NumberField K] [Algebra K F] [IsScalarTower ℚ K F]

/-- Relative arithmetic local degree, with base place retained in the type. -/
def relativeEF (v : NumberField.FinitePlace K) (w : NumberField.FinitePlace F)
    [w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal] : ℕ :=
  w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) *
    w.maximalIdeal.asIdeal.inertiaDeg (𝓞 K)

/-- The exact relative factor in weights when restricting from F to K.
This uses multiplicativity of actual ramification and inertia, not a
second copy of the absolute weight of w. -/
theorem mass_eq_relative_ef (v : NumberField.FinitePlace K) (w : NumberField.FinitePlace F)
    [w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal] :
    (GlobalFinitePlaces.ofNumberField F).mass w =
      (GlobalFinitePlaces.ofNumberField K).mass v *
        (relativeEF v w:ℝ)/(Module.finrank K F:ℝ) := by
  have et := Ideal.ramificationIdx_tower (R := ℤ) v.maximalIdeal.asIdeal w.maximalIdeal.asIdeal
  have ft := Ideal.inertiaDeg_tower (R := ℤ) v.maximalIdeal.asIdeal w.maximalIdeal.asIdeal
  have dt := Module.finrank_mul_finrank ℚ K F
  have hK : (Module.finrank ℚ K:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hF : (Module.finrank K F:ℝ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [mass_eq_absolute_ef, mass_eq_absolute_ef,← dt]
  change ((w.maximalIdeal.asIdeal.ramificationIdx ℤ:ℝ) *
      w.maximalIdeal.asIdeal.inertiaDeg ℤ) / ((Module.finrank ℚ K * Module.finrank K F:ℕ):ℝ) = _
  rw [et,ft]
  simp only [relativeEF,Nat.cast_mul]
  field_simp [hK,hF]


omit [IsScalarTower ℚ K F] in
theorem same_prime_in_tower (v : NumberField.FinitePlace K) (w : NumberField.FinitePlace F)
    [w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal] : p w = p v := by
  have eq : GlobalFinitePlaces.contractedIdeal w = GlobalFinitePlaces.contractedIdeal v := by
    change w.maximalIdeal.asIdeal.under ℤ = v.maximalIdeal.asIdeal.under ℤ
    rw [← Ideal.under_under (A := ℤ) (B := (𝓞 K)) w.maximalIdeal.asIdeal,
      ← w.maximalIdeal.asIdeal.over_def v.maximalIdeal.asIdeal]
  exact congrArg (fun I : Ideal ℤ => (Submodule.IsPrincipal.generator I).natAbs) eq

omit [IsScalarTower ℚ K F] in
/-- Chart depth is invariant under pullback along the actual number-field
place tower. The absolute raw valuation scales by the relative ramification
index, and exactly the same factor cancels in the base-p normalization. -/
theorem normalized_restrict_tower (v : NumberField.FinitePlace K) (w : NumberField.FinitePlace F)
    [w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal] {y : K} (hy : y ≠ 0) :
    (GlobalFinitePlaces.ofNumberField F).normalized w (algebraMap K F y) =
      (GlobalFinitePlaces.ofNumberField K).normalized v y := by
  let _ := w.maximalIdeal.isPrime
  have hp : Ideal.map (algebraMap (𝓞 K) (𝓞 F)) v.maximalIdeal.asIdeal ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot v.maximalIdeal.ne_bot
  have idx := Ideal.ramificationIdx'_eq_ramificationIdx' v.maximalIdeal.asIdeal w.maximalIdeal.asIdeal hp
  have hv := HeightOneSpectrum.valuation_liesOver F v.maximalIdeal w.maximalIdeal y
  have raw : (rawExponent (w.maximalIdeal.valuation F) (algebraMap K F y):ℝ) =
      (w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K):ℝ) *
        (rawExponent (v.maximalIdeal.valuation K) y:ℝ) := by
    unfold rawExponent
    rw [← hv,WithZero.log_pow,Int.nsmul_eq_mul,idx]
    push_cast
    ring
  have he : e w = e v * w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) :=
    Ideal.ramificationIdx_tower (R := ℤ) v.maximalIdeal.asIdeal w.maximalIdeal.asIdeal
  have hp' : p w = p v := same_prime_in_tower v w
  rw [normalized_eq_raw_exponent w ((map_ne_zero (algebraMap K F)).mpr hy),
    normalized_eq_raw_exponent v hy,raw,hp',he,Nat.cast_mul]
  have H₁ : (e v:ℝ) ≠ 0 := by exact_mod_cast (e_pos v).ne'
  have H₂ : (w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K):ℝ) ≠ 0 := by
    intro h
    have hz : w.maximalIdeal.asIdeal.ramificationIdx (𝓞 K) = 0 := by exact_mod_cast h
    have hpos := e_pos w
    rw [he,hz,mul_zero] at hpos
    omega
  field_simp [H₁,H₂]


/-- Concrete completion-degree bridge. The finite-dimensional DVR
identity for the actual completion extension is the sole extra
premise here; the absolute weight on F is kept distinct from the
relative multiplier of the base-place weight. -/
theorem mass_eq_relative_completion (v : NumberField.FinitePlace K)
    (w : NumberField.FinitePlace F)
    [w.maximalIdeal.asIdeal.LiesOver v.maximalIdeal.asIdeal]
    [Algebra (v.maximalIdeal.adicCompletion K) (w.maximalIdeal.adicCompletion F)]
    (degree_is_ef :
      Module.finrank (v.maximalIdeal.adicCompletion K) (w.maximalIdeal.adicCompletion F) =
        relativeEF v w) :
    (GlobalFinitePlaces.ofNumberField F).mass w =
      (GlobalFinitePlaces.ofNumberField K).mass v *
        (Module.finrank (v.maximalIdeal.adicCompletion K) (w.maximalIdeal.adicCompletion F):ℝ) /
          (Module.finrank K F:ℝ) := by
  rw [degree_is_ef]
  exact mass_eq_relative_ef v w

end Tower

end NumberFieldWeights
end
end StrongRudin.FixedPivot

#print axioms StrongRudin.FixedPivot.NumberFieldWeights.mass_eq_absolute_ef
#print axioms StrongRudin.FixedPivot.NumberFieldWeights.normalized_eq_raw_exponent
#print axioms StrongRudin.FixedPivot.NumberFieldWeights.mass_eq_relative_ef
#print axioms StrongRudin.FixedPivot.NumberFieldWeights.normalized_restrict_tower
