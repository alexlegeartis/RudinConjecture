import StrongRudin.FixedPivotOddActual
import StrongRudin.FixedPivotFinitePrime

namespace StrongRudin.FixedPivot.GlobalFinitePlaces
open Real WithZero IsDedekindDomain
open scoped NumberField
noncomputable section
variable {F : Type*} [Field F] [NumberField F]

private theorem nf_log_raw (v : NumberField.FinitePlace F) {x : F} (hx : x≠0) :
    log (v x) =
      -(rawExponent (v.maximalIdeal.valuation F) x:ℝ) *
        log (Ideal.absNorm v.maximalIdeal.asIdeal:ℝ) := by
  have hn := (v.maximalIdeal.valuation F).ne_zero_iff.mpr hx
  rw [← v.norm_embedding_eq,NumberField.FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ hn,NNReal.coe_zpow,log_zpow,
    toAdd_unzero_eq_log hn,rawExponent,Int.cast_neg,neg_neg]
  norm_cast

/-- Literal number-field normalization: the real place order equals the
discrete exponent divided by the exponent of the rational prime at the
same maximal ideal. In particular no second valuation is chosen. -/
theorem oddRealOrder_eq_rawExponent (v : NumberField.FinitePlace F)
    (odd : (ofNumberField F).prime v ≠ 2) {x : F} (hx : x≠0) :
    ((ofNumberField F).oddRealOrder v odd).ν x =
      (rawExponent (v.maximalIdeal.valuation F) x:ℝ) /
        (rawExponent (v.maximalIdeal.valuation F) ((ofNumberField F).prime v:F):ℝ) := by
  let Q := ofNumberField F
  let p := Q.prime v
  let a := (rawExponent (v.maximalIdeal.valuation F) x:ℝ)
  let e := (rawExponent (v.maximalIdeal.valuation F) (p:F):ℝ)
  let L := log (Ideal.absNorm v.maximalIdeal.asIdeal:ℝ)
  have pd : (p:F)≠0 := by exact_mod_cast (Q.isPrime v).ne_zero
  have Ll : 0 < L := log_pos (by exact_mod_cast (NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal))
  have h := nf_log_raw v hx
  have k := nf_log_raw v pd
  change log (v x) = -a*L at h
  change log (v (p:F)) = -e*L at k
  have g : log (v (p:F)) < 0 := Q.localPrime_log_neg v
  rw [k] at g
  have he : 0 < e := by
    by_contra ht
    have H := mul_nonneg (show 0 ≤ -e by linarith only [ht]) Ll.le
    linarith only [H,g]
  have leg := Q.oddRealOrder_raw v odd x
  change Q.normalized v x = -((Q.oddRealOrder v odd).ν x)*log (p:ℝ) at leg
  have Lp : 0 < log (p:ℝ) := Q.prime_log_pos v
  change (Q.oddRealOrder v odd).ν x = a/e
  apply (mul_left_cancel₀ (neg_ne_zero.mpr Lp.ne'))
  rw [show -(log (p:ℝ))*(Q.oddRealOrder v odd).ν x=Q.normalized v x by linarith only [leg]]
  have bb : Q.normalized v x = (-log (p:ℝ) / (-e*L)) * (-a*L) := by
    change (-log (p:ℝ) / log (v (p:F))) * log (v x)=_
    rw [k,h]
  rw [bb]
  field_simp [he.ne',Ll.ne']

/-- The denominator of the normalized exponent is the actual absolute
ramification index of this finite prime over its rational contraction. -/
theorem rawExponent_rational_ramification (v : NumberField.FinitePlace F) :
    rawExponent (v.maximalIdeal.valuation F) ((ofNumberField F).prime v:F) =
      ((contractedIdeal v).ramificationIdx' v.maximalIdeal.asIdeal:ℤ) := by
  let p := (ofNumberField F).prime v
  let inst : Fact p.Prime := ⟨(ofNumberField F).isPrime v⟩
  have eq : (StrongRudin.FixedPivot.rationalPrime p).asIdeal=contractedIdeal v := by
    change Ideal.span {(p:ℤ)}=contractedIdeal v
    exact (Int.span_natAbs _).trans (Ideal.span_singleton_generator _)
  let lie : v.maximalIdeal.asIdeal.LiesOver (StrongRudin.FixedPivot.rationalPrime p).asIdeal := ⟨eq⟩
  have pn : (p:ℚ)≠0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have he := finitePrime_rawExponent_rat (p:=p) v.maximalIdeal pn
  rw [map_natCast,padicValRat.self ((Fact.out : p.Prime).one_lt),mul_one,eq] at he
  exact he

theorem oddRealOrder_eq_rawRamification (v : NumberField.FinitePlace F)
    (odd : (ofNumberField F).prime v ≠ 2) {x : F} (hx : x≠0) :
    ((ofNumberField F).oddRealOrder v odd).ν x =
      (rawExponent (v.maximalIdeal.valuation F) x:ℝ) /
        ((contractedIdeal v).ramificationIdx' v.maximalIdeal.asIdeal:ℝ) := by
  rw [oddRealOrder_eq_rawExponent v odd hx,rawExponent_rational_ramification v,Int.cast_natCast]

end
end StrongRudin.FixedPivot.GlobalFinitePlaces
