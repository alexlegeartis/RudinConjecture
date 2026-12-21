import StrongRudin.FixedPivotStableIngress
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

namespace StrongRudin.FixedPivot
open Real IsDedekindDomain WithZero
open scoped NumberField
noncomputable section

namespace ActualPadicChart

variable (p : ℕ) [Fact p.Prime]

/-- The actual additive p-adic frequency valuation used by the
spectral theorem, in log-p units, including +∞ for zero. -/
def ν (a : ℂ_[p]) : WithTop ℝ := by
  classical
  exact if a=0 then ⊤ else ((-log ‖a‖ : ℝ):WithTop ℝ)

theorem norm_p : ‖(p:ℂ_[p])‖ = (p:ℝ)⁻¹ := by
  have h := PadicComplex.norm_extends' p (p:ℚ_[p])
  change ‖algebraMap ℚ_[p] ℂ_[p] (p:ℚ_[p])‖ = _ at h
  rw [map_natCast,Padic.norm_p] at h
  exact h

theorem nu_prime : ν p (p:ℂ_[p]) = (log (p:ℝ):WithTop ℝ) := by
  have hp : (p:ℂ_[p]) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  simp [ν, hp, norm_p, log_inv]

theorem antitone_norm {a b : ℂ_[p]} (h : ‖a‖≤‖b‖) : ν p b ≤ ν p a := by
  by_cases ha : a=0
  · simp [ν, ha]
  · have hb : b≠0 := by
      intro hz
      simp [hz] at h
      exact ha h
    simp only [ν,if_neg ha,if_neg hb,WithTop.coe_le_coe]
    exact neg_le_neg (log_le_log (norm_pos_iff.mpr ha) h)

theorem nu_neg (a : ℂ_[p]) : ν p (-a)=ν p a := by
  by_cases h : a=0
  · simp [ν,h]
  · simp [ν,h,neg_ne_zero.mpr h]

theorem nu_add (a b : ℂ_[p]) : min (ν p a) (ν p b) ≤ ν p (a+b) := by
  have h := PadicComplex.isNonarchimedean p a b
  rcases le_total ‖a‖ ‖b‖ with e|e
  · exact (min_le_right _ _).trans (antitone_norm p (h.trans_eq (max_eq_right e)))
  · exact (min_le_left _ _).trans (antitone_norm p (h.trans_eq (max_eq_left e)))

/-- An integral difference of the two logarithmic derivatives gives
the identical clipped d in the actual Cp. This handles zero jets
without inventing a real value for ν(0). -/
theorem clipped_of_integral_log_difference (t d₁ d₂ : ℂ_[p]) (ht : t ≠ 0)
    (hint : ‖d₁/t-d₂/t‖≤1) :
    min (ν p t) (ν p d₁) = min (ν p t) (ν p d₂) := by
  have hnorm : ‖d₁-d₂‖ ≤ ‖t‖ := by
    rw [← sub_div,norm_div,div_le_iff₀ (norm_pos_iff.mpr ht),one_mul] at hint
    exact hint
  have hc := antitone_norm p hnorm
  rw [show ν p t = ((-log ‖t‖:ℝ):WithTop ℝ) by simp [ν,ht]] at hc ⊢
  exact NumberFieldWindow.clipped_jet_agrees (ν p) (nu_neg p) (nu_add p) hc

variable {F : Type*} [Field F] [NumberField F]

/-- An extension of a place is tested on all finite-place units.
Only this test, not a quantitative isometry, is required below. -/
def UnitTest (v : NumberField.FinitePlace F) (j : F →+* ℂ_[p]) : Prop :=
  ∀ x : F, rawExponent (v.maximalIdeal.valuation F) x = 0 → x≠0 → ‖j x‖ = 1

/-- It suffices to say that the embedding takes integral elements at v
to the valuation ring of Cp, which is the usual induction condition
on the two valuation rings. Power calibration supplies equality. -/
theorem unitTest_of_preserves_integral (v : NumberField.FinitePlace F) (j : F →+* ℂ_[p])
    (integral : ∀ x : F, 0 ≤ rawExponent (v.maximalIdeal.valuation F) x → x≠0 →
      ‖j x‖ ≤ 1) :
    UnitTest p v j := by
  intro x hx h0
  have A := integral x hx.ge h0
  have hi : rawExponent (v.maximalIdeal.valuation F) x⁻¹ = 0 := by
    unfold rawExponent at hx ⊢
    rw [map_inv₀,WithZero.log_inv,neg_neg]
    omega
  have B := integral x⁻¹ hi.ge (inv_ne_zero h0)
  rw [map_inv₀,norm_inv] at B
  have nz : ‖j x‖ ≠ 0 := (norm_pos_iff.mpr ((map_ne_zero j).mpr h0)).ne'
  have C := mul_le_mul_of_nonneg_right B (norm_nonneg (j x))
  rw [inv_mul_cancel₀ nz,one_mul] at C
  exact le_antisymm A C

theorem raw_at_rational_prime (v : NumberField.FinitePlace F)
    (hp : p = NumberFieldWeights.p v) :
    rawExponent (v.maximalIdeal.valuation F) (p:F) = NumberFieldWeights.e v := by
  let P := GlobalFinitePlaces.ofNumberField F
  have h := P.normalized_nat v p (Fact.out : p.Prime).pos
  have chi : P.prime v = p := hp.symm
  rw [chi,(Fact.out : p.Prime).factorization_self,Nat.cast_one,neg_one_mul] at h
  rw [NumberFieldWeights.normalized_eq_raw_exponent v
    (by exact_mod_cast (Fact.out : p.Prime).ne_zero),← hp] at h
  have e0 : (NumberFieldWeights.e v:ℝ) ≠ 0 := by exact_mod_cast (NumberFieldWeights.e_pos v).ne'
  have p0 : log (p:ℝ) ≠ 0 := (log_pos (by exact_mod_cast (Fact.out : p.Prime).one_lt)).ne'
  have q : -(rawExponent (v.maximalIdeal.valuation F) (p:F):ℝ) /
      (NumberFieldWeights.e v:ℝ) = -(1:ℝ) :=
    mul_right_cancel₀ p0 (by simpa only [neg_one_mul] using h)
  field_simp [e0] at q
  exact_mod_cast (neg_inj.mp q)

/-- A chosen embedding inducing the actual place (expressed by the
unit test) has exactly the normalized local log on all nonzero
elements. For x use the unit x^e / p^(ord_v x) and calibrate at p. -/
theorem normalized_log_eq_of_unit_test (v : NumberField.FinitePlace F)
    (hp : p = NumberFieldWeights.p v) (j : F →+* ℂ_[p])
    (test : UnitTest p v j) {x : F} (hx : x ≠ 0) :
    log ‖j x‖ = (GlobalFinitePlaces.ofNumberField F).normalized v x := by
  let V := v.maximalIdeal.valuation F
  let k := rawExponent V x
  let e := NumberFieldWeights.e v
  have hpF : (p:F) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hP := raw_at_rational_prime p v hp
  change rawExponent V (p:F) = e at hP
  have unit : rawExponent V ((x^e)/(p:F)^k)=0 := by
    have hxv := V.ne_zero_iff.mpr hx
    have hpv := V.ne_zero_iff.mpr hpF
    unfold rawExponent
    rw [map_div₀,map_pow,map_zpow₀,WithZero.log_div
      (pow_ne_zero _ hxv) (zpow_ne_zero _ hpv),WithZero.log_pow,WithZero.log_zpow]
    change -(e • (V x).log-k • (V (p:F)).log) = 0
    rw [Int.nsmul_eq_mul,Int.zsmul_eq_mul]
    change -((e:ℤ) * (V x).log - (-(V x).log)*(V (p:F)).log)=0
    unfold rawExponent at hP
    linear_combination (V x).log * hP
  have hlog := congrArg log (test _ unit (div_ne_zero (pow_ne_zero _ hx) (zpow_ne_zero _ hpF)))
  have hxJ : 0 < ‖j x‖ := norm_pos_iff.mpr ((map_ne_zero j).mpr hx)
  have hpJ : j (p:F)=(p:ℂ_[p]) := map_natCast j p
  have ppos : 0 < ‖(p:ℂ_[p])‖ := norm_pos_iff.mpr (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  rw [map_div₀,map_pow,map_zpow₀,hpJ,norm_div,norm_pow,norm_zpow,
    log_div (pow_ne_zero _ hxJ.ne') (zpow_ne_zero _ ppos.ne'),
    log_pow,log_zpow,norm_p,log_inv,log_one] at hlog
  rw [NumberFieldWeights.normalized_eq_raw_exponent v hx,← hp]
  change log ‖j x‖ = -(k:ℝ)/(e:ℝ)*log (p:ℝ)
  have e0 : (e:ℝ) ≠ 0 := by exact_mod_cast (NumberFieldWeights.e_pos v).ne'
  field_simp [e0]
  linarith only [hlog,show -(k:ℝ)*log (p:ℝ) = (k:ℝ)*(-log (p:ℝ)) by ring]

/-- The local depth c used in the prize is the actual value ν(t) of
its primitive chart after the chosen embedding into Cp. -/
theorem chart_depth_in_Cp (v : NumberField.FinitePlace F)
    (hp : p = NumberFieldWeights.p v) (j : F →+* ℂ_[p]) (test : UnitTest p v j)
    (a b : F) (ha : a≠0) (hb : b≠0) (hc : b-a≠0) :
    ν p (j (NumberFieldWindow.chartT v (a,b))) =
      ((GlobalFinitePlaces.ofNumberField F).markDepth v a b : WithTop ℝ) := by
  have ht := NumberFieldWindow.chart_parameter_ne_zero v a b ha hb hc
  rw [ν,if_neg ((map_ne_zero j).mpr ht), normalized_log_eq_of_unit_test p v hp j test ht]
  have c := NumberFieldWindow.chart_depth v a b ha hb hc
  change -(GlobalFinitePlaces.ofNumberField F).normalized v (NumberFieldWindow.chartT v (a,b)) = _ at c
  exact congrArg (fun r : ℝ => (r:WithTop ℝ)) c


/-- Clear the two genuine chart premises of external Lemma 2.4.
The chosen Fontaine coefficient is an element of Cp; no assumption
that it belongs to the algebraic number field is made. -/
theorem chart_lemma2_4_premises (v : NumberField.FinitePlace F)
    (hp : p = NumberFieldWeights.p v) (j : F →+* ℂ_[p]) (test : UnitTest p v j)
    (a b : F) (ha : a≠0) (hb : b≠0) (hc : b-a≠0)
    (deriv : ℂ_[p]) (lower : ℝ) (deriv_bound : (lower:WithTop ℝ) ≤ ν p deriv) :
    let c := (GlobalFinitePlaces.ofNumberField F).markDepth v a b
    let d := min c lower
    0 ≤ c ∧ d ≤ c ∧
      (c:WithTop ℝ) ≤ ν p (j (NumberFieldWindow.chartT v (a,b))) ∧
      (d:WithTop ℝ) ≤ ν p deriv := by
  dsimp only
  refine ⟨(GlobalFinitePlaces.ofNumberField F).markDepth_nonneg v a b,
    min_le_left _ _, ?_, ?_⟩
  · exact (chart_depth_in_Cp p v hp j test a b ha hb hc).ge
  · exact (WithTop.coe_le_coe.mpr (min_le_right _ _)).trans deriv_bound

end ActualPadicChart
end
end StrongRudin.FixedPivot

#print axioms StrongRudin.FixedPivot.ActualPadicChart.clipped_of_integral_log_difference
#print axioms StrongRudin.FixedPivot.ActualPadicChart.normalized_log_eq_of_unit_test
#print axioms StrongRudin.FixedPivot.ActualPadicChart.chart_lemma2_4_premises
