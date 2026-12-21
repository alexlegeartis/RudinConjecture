import StrongRudin.FixedPivotDyadicAffineLog
import StrongRudin.FixedPivotDyadicRootIntegral
import StrongRudin.DyadicAffineNormCost

namespace StrongRudin.FixedPivot.FontaineBridge
open StrongRudin.Archimedean
open scoped NumberField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
local instance affineNormalizationPrime (v : NumberField.FinitePlace F) :
    Fact (NumberFieldWeights.p v).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

variable (v : NumberField.FinitePlace F)
local notation "C" => CpAt v

/-- Choose the integral orientation of the actual root ratio and keep the
root square as a common factor of both final coordinates. -/
theorem dyadic_scale_orient {r s : F} (hr : r≠0) (hs : s≠0)
    (hri : IsIntegral ℤ r) (hsi : IsIntegral ℤ s) :
    ∃ t scale : C, ‖t‖≤1 ∧ ‖scale‖≤1 ∧ scale≠0 ∧
      (t = ActualCompletion.inducingEmbedding v (r/s) ∨
       t = ActualCompletion.inducingEmbedding v (s/r)) ∧
      ActualCompletion.inducingEmbedding v (stepPair r s).1 = scale^2*(2*(t^2+1)) ∧
      ActualCompletion.inducingEmbedding v (stepPair r s).2 = scale^2*(t+1)^2 := by
  let φ := ActualCompletion.inducingEmbedding v
  have pR : φ r ≠ 0 := (map_ne_zero φ).mpr hr
  have pS : φ s ≠ 0 := (map_ne_zero φ).mpr hs
  have ir : ‖φ r‖≤1 := actual_norm_le_one_of_integral v hri
  have is : ‖φ s‖≤1 := actual_norm_le_one_of_integral v hsi
  by_cases h : ‖φ r‖≤‖φ s‖
  · refine ⟨φ (r/s),φ s,?_,is,pS,Or.inl rfl,?_,?_⟩
    · rw [map_div₀,norm_div,div_le_one₀ (norm_pos_iff.mpr pS)]
      exact h
    · change φ (2*(r^2+s^2)) = _
      rw [map_mul,map_ofNat,map_add,map_pow,map_pow,map_div₀]
      field_simp
    · change φ ((r+s)^2) = _
      rw [map_pow,map_add,map_div₀]
      field_simp
  · refine ⟨φ (s/r),φ r,?_,ir,pR,Or.inr rfl,?_,?_⟩
    · rw [map_div₀,norm_div,div_le_one₀ (norm_pos_iff.mpr pR)]
      exact le_of_not_ge h
    · change φ (2*(r^2+s^2)) = _
      rw [map_mul,map_ofNat,map_add,map_pow,map_pow,map_div₀]
      field_simp
      ring
    · change φ ((r+s)^2) = _
      rw [map_pow,map_add,map_div₀]
      field_simp
      ring

/-- Any chosen maximal-norm chart denominator dominates the norm of
both actual coordinates after the integral common scaling. -/
theorem dyadic_chart_denominator_log {z : F×F} (h₁ : z.1≠0) (h₂ : z.2≠0)
    {scale A B den : C}
    (hs : ‖scale‖≤1) (ha : ‖A‖≤‖den‖) (hb : ‖B‖≤‖den‖)
    (ca : ActualCompletion.inducingEmbedding v z.1 = scale^2*A)
    (cb : ActualCompletion.inducingEmbedding v z.2 = scale^2*B) :
    max ((Q F).normalized v z.1) ((Q F).normalized v z.2) ≤ Real.log ‖den‖ := by
  rw [← ActualCompletion.inducingEmbedding_normalized v h₁,
      ← ActualCompletion.inducingEmbedding_normalized v h₂]
  apply max_le
  · apply Real.log_le_log (norm_pos_iff.mpr ((map_ne_zero _).mpr h₁))
    rw [ca,norm_mul,norm_pow]
    simpa only [one_mul] using mul_le_mul (pow_le_one₀ (norm_nonneg _) hs) ha
      (norm_nonneg _) zero_le_one
  · apply Real.log_le_log (norm_pos_iff.mpr ((map_ne_zero _).mpr h₂))
    rw [cb,norm_mul,norm_pow]
    simpa only [one_mul] using mul_le_mul (pow_le_one₀ (norm_nonneg _) hs) hb
      (norm_nonneg _) zero_le_one

/-- Exact polynomial charts after orienting the actual final ratio to be
integral. In every case the denominator is a maximal-norm integral
coordinate, and the original real normalization is already controlled. -/
theorem dyadic_oriented_chart {r s : F} (hr : r≠0) (hs : s≠0)
    (hri : IsIntegral ℤ r) (hsi : IsIntegral ℤ s)
    (hz₁ : (stepPair r s).1≠0) (hz₂ : (stepPair r s).2≠0)
    (hp : (Q F).prime v = 2) :
    ∃ t den : C, ‖t‖≤1 ∧ den≠0 ∧ ‖den‖≤1 ∧
      (t = ActualCompletion.inducingEmbedding v (r/s) ∨
       t = ActualCompletion.inducingEmbedding v (s/r)) ∧
      max ((Q F).normalized v (stepPair r s).1)
        ((Q F).normalized v (stepPair r s).2) ≤ Real.log ‖den‖ ∧
      let a := 2*(t^2+1)
      let b := (t+1)^2
      let c := ActualCompletion.inducingEmbedding v (NumberFieldWindow.chartT v (stepPair r s))
      (den=b ∧ c=a/b) ∨ (den=a ∧ c=b/a) ∨ (den=b ∧ c=(b-a)/b) := by
  let z := stepPair r s
  let φ := ActualCompletion.inducingEmbedding v
  obtain ⟨t,scale,ht,hsN,hs0,orient,ca,cb⟩ := dyadic_scale_orient v hr hs hri hsi
  let a : C := 2*(t^2+1)
  let b : C := (t+1)^2
  have p₁ : 0 < ‖φ z.1‖ := norm_pos_iff.mpr ((map_ne_zero φ).mpr hz₁)
  have p₂ : 0 < ‖φ z.2‖ := norm_pos_iff.mpr ((map_ne_zero φ).mpr hz₂)
  have ca' : φ z.1 = scale^2*a := ca
  have cb' : φ z.2 = scale^2*b := cb
  have ha : a ≠ 0 := by intro h; rw [ca',h,mul_zero,norm_zero] at p₁; exact p₁.false
  have hb : b ≠ 0 := by intro h; rw [cb',h,mul_zero,norm_zero] at p₂; exact p₂.false
  have hsc : 0 < ‖scale‖^2 := pow_pos (norm_pos_iff.mpr hs0) _
  have na := ActualCompletion.inducingEmbedding_normalized v hz₁
  have nb := ActualCompletion.inducingEmbedding_normalized v hz₂
  have order (h : (Q F).normalized v z.1 ≤ (Q F).normalized v z.2) : ‖a‖ ≤ ‖b‖ := by
    have h' := (Real.log_le_log_iff p₁ p₂).mp (na.trans_le (h.trans_eq nb.symm))
    apply (mul_le_mul_iff_of_pos_left hsc).mp
    simpa only [ca',cb',norm_mul,norm_pow] using h'
  have revorder (h : (Q F).normalized v z.2 ≤ (Q F).normalized v z.1) : ‖b‖ ≤ ‖a‖ := by
    have h' := (Real.log_le_log_iff p₂ p₁).mp (nb.trans_le (h.trans_eq na.symm))
    apply (mul_le_mul_iff_of_pos_left hsc).mp
    simpa only [ca',cb',norm_mul,norm_pow] using h'
  have four : ‖(4:C)‖ = (1/4:ℝ) := Numeric.Concrete.actual_dyadic_four_norm v hp
  have twoSq : ‖(2:C)‖^2 = (1/4:ℝ) := by
    rw [← norm_pow,show (2:C)^2=4 by norm_num,four]
  have two : ‖(2:C)‖ ≤ 1 := by nlinarith only [twoSq,norm_nonneg (2:C),sq_nonneg (‖(2:C)‖-1)]
  have hA : ‖a‖ ≤ 1 := by
    have ha' : ‖t^2+(1:C)‖ ≤ 1 := by
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (by rw [norm_pow,norm_one]; exact max_le (pow_le_one₀ (norm_nonneg _) ht) le_rfl)
    dsimp only [a]
    rw [norm_mul]
    exact mul_le_one₀ two (norm_nonneg _) ha'
  have hB : ‖b‖ ≤ 1 := by
    dsimp only [b]
    rw [norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (by rw [norm_one]; exact max_le ht le_rfl)
  have Aeq : φ (z.1/z.2) = a/b := by
    rw [map_div₀,ca',cb']
    field_simp
  have Beq : φ (z.2/z.1) = b/a := by
    rw [map_div₀,ca',cb']
    field_simp
  have Ceq : φ ((z.2-z.1)/z.2) = (b-a)/b := by
    rw [map_div₀,map_sub,ca',cb']
    field_simp
  have chart := (show NumberFieldWindow.chartT v z =
      if (Q F).normalized v z.1 < (Q F).normalized v z.2 then z.1/z.2
      else if (Q F).normalized v z.2 < (Q F).normalized v z.1 then z.2/z.1
      else (z.2-z.1)/z.2 from rfl)
  by_cases h : (Q F).normalized v z.1 < (Q F).normalized v z.2
  · refine ⟨t,b,ht,hb,hB,orient,
      dyadic_chart_denominator_log v hz₁ hz₂ hsN (order h.le) le_rfl ca' cb',Or.inl ⟨rfl,?_⟩⟩
    rw [chart,if_pos h,Aeq]
  · by_cases k : (Q F).normalized v z.2 < (Q F).normalized v z.1
    · refine ⟨t,a,ht,ha,hA,orient,
        dyadic_chart_denominator_log v hz₁ hz₂ hsN le_rfl (revorder k.le) ca' cb',Or.inr (Or.inl ⟨rfl,?_⟩)⟩
      rw [chart,if_neg h,if_pos k,Beq]
    · refine ⟨t,b,ht,hb,hB,orient,
        dyadic_chart_denominator_log v hz₁ hz₂ hsN (order (le_of_not_gt k)) le_rfl ca' cb',
        Or.inr (Or.inr ⟨rfl,?_⟩)⟩
      rw [chart,if_neg h,if_neg k,Ceq]

#print axioms StrongRudin.FixedPivot.FontaineBridge.dyadic_oriented_chart

end
end StrongRudin.FixedPivot.FontaineBridge

#print axioms StrongRudin.FixedPivot.FontaineBridge.dyadic_scale_orient
#print axioms StrongRudin.FixedPivot.FontaineBridge.dyadic_chart_denominator_log
