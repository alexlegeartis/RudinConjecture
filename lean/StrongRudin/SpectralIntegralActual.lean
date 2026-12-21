import StrongRudin.SpectralKernelArea
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

namespace StrongRudin.SpectralSlice
open Real Set MeasureTheory
noncomputable section

theorem kernel_intervalIntegrable {c d w u v : ℝ} (hu : 0 < u) (huv : u ≤ v) :
    IntervalIntegrable (kernelDensity c d w) volume u v := by
  apply ContinuousOn.intervalIntegrable
  rw [uIcc_of_le huv]
  exact (kernelDensity_continuousOn_positive c d w).mono fun _ h => hu.trans_le h.1

theorem actual_kernelIntegralRules (c d w : ℝ) :
    IntegralRules (kernelDensity c d w) (fun a b => ∫ u in a..b, kernelDensity c d w u) where
  add _a _b _c h₀ hab hbc :=
    intervalIntegral.integral_add_adjacent_intervals
      (kernel_intervalIntegrable h₀ hab) (kernel_intervalIntegrable (h₀.trans_le hab) hbc)
  primitive _a _b _g h₀ hab cont deriv :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab cont deriv
      (kernel_intervalIntegrable h₀ hab)

/-- The evaluated expression in the repository is the literal
Lebesgue interval integral occurring in Lemma 2.4, not a free scalar. -/
theorem actual_kernelArea_eq_integral {c d w : ℝ} (hc : 0 ≤ c) (hd : d ≤ c) (hw : 0 ≤ w) :
    kernelArea c d w = ∫ u in 1..T, I₂ c d (u*w)/u^2 :=
  (interval_value_eq_kernelArea hc hd hw (actual_kernelIntegralRules c d w)).symm

/-- Transfer the actual order-two pivot inequality against dR to the
integrated slot. The function pv is the sum of the two external pivot
outputs at frequency u; there are no scalar contacts in this band. -/
theorem actual_isolatedLayer_ingress {c d w : ℝ} (hc : 0 ≤ c) (hd : d ≤ c) (hw : 0 ≤ w)
    (pv : ℝ → ℝ) (integrable : IntervalIntegrable (fun u => pv u/u^2) volume 1 T)
    (lemma2_4 : ∀ u ∈ Ioo (1:ℝ) T, I₂ c d (u*w) ≤ pv u) :
    kernelArea c d w ≤ ∫ u in 1..T, pv u/u^2 := by
  rw [actual_kernelArea_eq_integral hc hd hw]
  exact intervalIntegral.integral_mono_on_of_le_Ioo (by norm_num [T])
    (kernel_intervalIntegrable (by norm_num) (by norm_num [T])) integrable
    (fun u hu => div_le_div_of_nonneg_right (lemma2_4 u hu) (sq_nonneg _))

end
end StrongRudin.SpectralSlice

#print axioms StrongRudin.SpectralSlice.actual_kernelArea_eq_integral
#print axioms StrongRudin.SpectralSlice.actual_isolatedLayer_ingress
