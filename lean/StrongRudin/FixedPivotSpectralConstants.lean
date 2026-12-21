import StrongRudin.FixedPivotSpectralPaper
import Mathlib.NumberTheory.Harmonic.EulerMascheroni
import Mathlib.Analysis.Real.Pi.Bounds

namespace StrongRudin.FixedPivot.SpectralPaper
open Finset Real
theorem gamma_from_harmonic32 {γ : ℝ}
    (h : (∑ i ∈ range 32, (1:ℝ)/(i+1)) - log 33 ≤ γ) :
    (56:ℝ)/100 ≤ γ := by
  have H := Real.log_div_le_sum_range_add (x := (1:ℝ)/65) (by norm_num) (by norm_num) 6
  have J := Real.log_div_le_sum_range_add (x := (1:ℝ)/3) (by norm_num) (by norm_num) 10
  rw [show (1+(1:ℝ)/65)/(1-1/65)=33/32 by norm_num] at H
  rw [show (1+(1:ℝ)/3)/(1-1/3)=2 by norm_num] at J
  have e : log 33 = log (33/32)+5*log 2 := by
    calc
      log (33:ℝ) = log ((33/32)*(2^5)) := by norm_num
      _ = log (33/32)+log (2^5) := Real.log_mul (by norm_num) (by norm_num)
      _ = log (33/32)+5*log 2 := by rw [Real.log_pow]; norm_num
  rw [e] at h
  norm_num [Finset.sum_range_succ] at H J h
  linarith only [H,J,h]
end StrongRudin.FixedPivot.SpectralPaper

#print axioms StrongRudin.FixedPivot.SpectralPaper.gamma_from_harmonic32

namespace StrongRudin.FixedPivot.SpectralPaper
open Finset Real

theorem actualEulerLower : (56:ℝ)/100 ≤ Real.eulerMascheroniConstant := by
  apply gamma_from_harmonic32
  have h := (Real.eulerMascheroniSeq_lt_eulerMascheroniConstant 32).le
  norm_num [Real.eulerMascheroniSeq,harmonic,Rat.cast_sum,one_div] at h ⊢
  exact h

theorem actualGammaLower :
    (2392:ℝ)/1000 ≤ Real.eulerMascheroniConstant + Real.log (2*Real.pi) := by
  have L := Real.sum_range_le_log_div (x := (21:ℝ)/29) (by norm_num) (by norm_num) 12
  rw [show (1+(21:ℝ)/29)/(1-21/29)=25/4 by norm_num] at L
  norm_num [Finset.sum_range_succ] at L
  have H := Real.log_le_log (by norm_num : (0:ℝ)<25/4)
    (by linarith only [Real.pi_gt_d2] : (25:ℝ)/4≤2*Real.pi)
  linarith only [L,H,actualEulerLower]

#print axioms actualGammaLower
end StrongRudin.FixedPivot.SpectralPaper
