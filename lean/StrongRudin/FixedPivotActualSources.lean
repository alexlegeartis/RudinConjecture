import StrongRudin.Main
import StrongRudin.FixedPivotPositiveRoots
import StrongRudin.FixedPivotJointGlobalBase
import StrongRudin.FixedPivotOddActualGlobalBase

namespace StrongRudin.FixedPivot.FontaineSource
open FontaineBridge SpectralPaper NumberFieldWindow
open StrongRudin.Archimedean CanonicalRadicalField.JointDyadic OddHandoff OddLeafRamification

local instance outerGalois (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) :
    IsGalois ℚ (jointField n x) := (jointField n x).isGalois

theorem actual_fixedPivot_estimates
    (S : ∀ (n : Fin 5 → ℕ) (x : Fin 5 → ℤ), PublishedSpectralInputs (jointField n x))
    (B : ∀ (n : Fin 5 → ℕ) (x : Fin 5 → ℤ), LocalTameDerivativeSource (jointField n x)) :
    Estimates := by
  apply estimates_of_positiveRoots
  intro q a hq _ha cp dv n x hn hx hit
  exact joint_windowEstimates_of_global_base hq.ne' hn hx hit cp dv (S n x) (B n x)
    (fun v odd => actualGlobalBaseLaw hn (jointLifts n x) v.val odd)

theorem strong_and_super_of_actual_sources
    (early : SmallCertificate) (windows : Certificate 20 101)
    (S : ∀ (n : Fin 5 → ℕ) (x : Fin 5 → ℤ), PublishedSpectralInputs (jointField n x))
    (B : ∀ (n : Fin 5 → ℕ) (x : Fin 5 → ℤ), LocalTameDerivativeSource (jointField n x)) :
    Claim ∧ SuperClaim :=
  strong_and_super_of_fixed_pivot early windows (actual_fixedPivot_estimates S B)

#print axioms strong_and_super_of_actual_sources
#print axioms actual_fixedPivot_estimates
end StrongRudin.FixedPivot.FontaineSource
