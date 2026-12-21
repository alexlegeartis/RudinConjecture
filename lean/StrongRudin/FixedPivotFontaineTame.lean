import StrongRudin.FixedPivotFontaineSource
import StrongRudin.FixedPivotSpectralCanonicalTame

namespace StrongRudin.FixedPivot.FontaineSource
open FontaineBridge SpectralPaper
open scoped NumberField
noncomputable section

/-- On the actual completed-field model the source interface has precisely
the three statements about first coefficients, isolated slots and height.
The index-one input is constructed by Lean from the same embedding. -/
theorem CanonicalSource.ofTameInCp {F : Type*} [Field F] [NumberField F] [IsGalois ℚ F]
    {A : V F → Type*} [∀ v, CommRing (A v)]
    {P : (v : V F) → IntegralPresentation v (A v)}
    (family : ∀ v, AtBaseSlot (P v)) (read : SlotRead F)
    (beal : ∀ v, Beal41 (family v) (ActualCompletion.TameInCp v))
    (isolated : isolatedSource family read)
    (stable : Source21 read (Real.eulerMascheroniConstant+Real.log (2*Real.pi))) :
    CanonicalSource family ActualCompletion.TameInCp read where
  beal := beal
  isolated := isolated
  stableHeight := stable
  ordinaryTame := ActualCompletion.tameInCp_of_absIndex_one

end
end StrongRudin.FixedPivot.FontaineSource

#print axioms StrongRudin.FixedPivot.FontaineSource.CanonicalSource.ofTameInCp
