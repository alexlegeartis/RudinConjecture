import StrongRudin.FixedPivotCpFontaine
import StrongRudin.FixedPivotFontaineTame
import StrongRudin.SquareZeroNumberFieldLift

namespace StrongRudin.FixedPivot.FontaineSource
open Real FontaineBridge SpectralPaper
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
local instance slotPrime (v : V F) : Fact (NumberFieldWeights.p v).Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local instance slotPrimeNonunit (v : V F) :
    Fact (¬ IsUnit (NumberFieldWeights.p v : 𝓞_ℂ_[NumberFieldWeights.p v])) :=
  ⟨cpInt_prime_nonunit (NumberFieldWeights.p v)⟩


/-- Lift the actual global number-field embedding through the actual
first-order Fontaine quotient. The lift is obtained by one exact
Newton correction in the proof of separable lifting. -/
def actualBaseSlot (v : V F) : AtBaseSlot (actualIntegralPresentation v) where
  lift := (StrongRudin.exists_numberField_lift _
    (actualThetaH_surjective v) (@actualThetaH_squareZero F _ _ v)
    (ActualCompletion.inducingEmbedding v)).choose
  reduces := (StrongRudin.exists_numberField_lift _
    (actualThetaH_surjective v) (@actualThetaH_squareZero F _ _ v)
    (ActualCompletion.inducingEmbedding v)).choose_spec
  kernel := actualThetaInv_kernel v
  regular := actualXiInv_regular v


/-- Equality with the restriction of any source lift that reduces to
the same actual embedding in the same first-order quotient. -/
theorem actualBaseSlot_lift_unique (v : V F)
    (L : F →+* (actualIntegralPresentation v).H02)
    (h : (actualIntegralPresentation v).thetaH.comp L = ActualCompletion.inducingEmbedding v) :
    (actualBaseSlot v).lift = L :=
  StrongRudin.numberField_lift_unique _ (@actualThetaH_squareZero F _ _ v)
    (ActualCompletion.inducingEmbedding v) _ L (actualBaseSlot v).reduces h


/-- The needed statements on the actual chosen Fontaine model. The
presentation, algebraic lifts, tame field at omitted places and the
integral compatibility rules are constructed separately by Lean. -/
structure ActualSourceInputs [IsGalois ℚ F] (read : SlotRead F) : Prop where
  tame : ∀ (v : V F) (t : F) (e : ℕ) (δ : CpAt v),
    t≠0 → ‖ActualCompletion.inducingEmbedding v t‖≤1 → 0<e →
    ActualCompletion.TameInCp v t e → (actualBaseSlot v).IsFirst t δ →
    (((- log ‖ActualCompletion.inducingEmbedding v t‖) -
      log (NumberFieldWeights.p v:ℝ):ℝ):WithTop ℝ) ≤
      ActualPadicChart.ν (NumberFieldWeights.p v) δ ∧
    ((((e:ℝ)⁻¹-1)*log (NumberFieldWeights.p v:ℝ):ℝ):WithTop ℝ) ≤
      ActualPadicChart.ν (NumberFieldWeights.p v) δ
  isolated : isolatedSource (fun v : V F => actualBaseSlot v) read
  stableHeight : Source21 read (Real.eulerMascheroniConstant + log (2*Real.pi))

theorem ActualSourceInputs.canonical [IsGalois ℚ F] {read : SlotRead F}
    (S : ActualSourceInputs read) :
    CanonicalSource (fun v : V F => actualBaseSlot v) ActualCompletion.TameInCp read :=
  CanonicalSource.ofTameInCp (fun v => actualBaseSlot v) read
    (fun v => (actualBaseSlot v).beal_of_tame (actualIntegralLocalLaws v) (S.tame v))
    S.isolated S.stableHeight

end
end StrongRudin.FixedPivot.FontaineSource

#print axioms StrongRudin.FixedPivot.FontaineSource.actualBaseSlot

#print axioms StrongRudin.FixedPivot.FontaineSource.actualBaseSlot_lift_unique

#print axioms StrongRudin.FixedPivot.FontaineSource.ActualSourceInputs.canonical
