import StrongRudin.FixedPivotFontaineSharedJet

namespace StrongRudin.FixedPivot.FontaineBridge
open StrongRudin.FixedPivot OddHandoff ActualPadicChart
open scoped NumberField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
local instance affineLogPrime (v : NumberField.FinitePlace F) :
    Fact (NumberFieldWeights.p v).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

/-- Cancel the affine denominator in the real derivative on this exact
dyadic chart. Zero coefficient is handled by the nonnegative depth
default, never by assigning it a finite logarithmic valuation. -/
theorem dyadic_shared_derivative_of_affine_norm
    (J : ∀ v : NumberField.FinitePlace F, PlaceJet v)
    (v : NumberField.FinitePlace F) (z : F×F)
    (hp : (Q F).prime v = 2)
    {B : CpAt v} (hB : B≠0) (hBi : ‖B‖≤1)
    (hsize : max ((Q F).normalized v z.1) ((Q F).normalized v z.2) ≤ Real.log ‖B‖)
    (hcost : ‖B‖^2*‖(J v).representative (NumberFieldWindow.chartT v z)‖ ≤
      Real.exp ((271/64:ℝ)*Real.log 2)) :
    -(17/4:ℝ)*Real.log 2 +
      2*max ((Q F).normalized v z.1) ((Q F).normalized v z.2) ≤
      sharedDerivative J z v := by
  let δ := (J v).representative (NumberFieldWindow.chartT v z)
  let n := max ((Q F).normalized v z.1) ((Q F).normalized v z.2)
  have logTwo : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hnB : 0 < ‖B‖ := norm_pos_iff.mpr hB
  have hsize' : n ≤ Real.log ‖B‖ := hsize
  change -(17/4:ℝ)*Real.log 2 + 2*n ≤
    commonChartDerivative (Q F) (actualJetValue J) (spectralChoiceDerivative J) z v
  rw [commonChartDerivative,dif_neg (fun h => h hp)]
  change _ ≤ (jetValue (NumberFieldWeights.p v) δ).getD ((Q F).markDepth v z.1 z.2)
  by_cases hδ : δ = 0
  · rw [jetValue,if_pos hδ]
    change _ ≤ (Q F).markDepth v z.1 z.2
    have lnB := Real.log_nonpos (norm_nonneg B) hBi
    have depth := (Q F).markDepth_nonneg v z.1 z.2
    linarith only [logTwo,hsize',lnB,depth]
  · rw [jetValue,if_neg hδ]
    change _ ≤ -Real.log ‖δ‖
    have hδp : 0 < ‖δ‖ := norm_pos_iff.mpr hδ
    have H := Real.log_le_log (mul_pos (pow_pos hnB 2) hδp) hcost
    rw [Real.log_mul ((pow_pos hnB 2).ne') hδp.ne',Real.log_pow,Real.log_exp] at H
    norm_num only [Nat.cast_ofNat] at H
    linarith only [H,hsize',logTwo]

end
end StrongRudin.FixedPivot.FontaineBridge

#print axioms StrongRudin.FixedPivot.FontaineBridge.dyadic_shared_derivative_of_affine_norm
