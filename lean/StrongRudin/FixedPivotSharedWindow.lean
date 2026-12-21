import StrongRudin.FixedPivotInducingEmbedding
import StrongRudin.FixedPivotFontaineSharedJet
import StrongRudin.FixedPivotSpectralAtPlaces
import StrongRudin.FixedPivotDyadicSum

namespace StrongRudin.FixedPivot.FontaineBridge
open Real StrongRudin.Archimedean OddHandoff NumberFieldWindow
open scoped NumberField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]

local instance factPrimeAtSharedWindow (v : NumberField.FinitePlace F) : Fact (NumberFieldWeights.p v).Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

/-- Coefficient choices made at the specific inducing embedding already
constructed by Lean. No new embedding or normalization hypothesis. -/
structure CoefficientChoices (v : NumberField.FinitePlace F) where
  isFirst : F → CpAt v → Prop
  representative : F → CpAt v
  valid : ∀ t, t ≠ 0 → ‖ActualCompletion.inducingEmbedding v t‖ ≤ 1 →
    isFirst t (representative t)

def CoefficientChoices.placeJet {v : NumberField.FinitePlace F}
    (C : CoefficientChoices v) : PlaceJet v where
  embedding := ActualCompletion.inducingEmbedding v
  induces := ActualCompletion.inducingEmbedding_unitTest v
  isFirst := C.isFirst
  representative := C.representative
  valid := C.valid

/-- The three inequalities of a single actual window use literally the same
B and G. Remaining assumptions are exact coefficient/spectral statements
and the local arithmetic inputs, not any of the three global inequalities. -/
theorem shared_window_estimates {q a : ℤ} {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0<x i) (hit : ∀ i, (x i)^2=a+q*n i)
    (cp : IsCoprime a q) (dv : 8 ∣ q)
    (D : Lifts F n x) (coh : CoherentSquare D)
    (ex : Set ℕ) (keep : (↑(OddSum.arithmeticSupport (x 4).toNat n) : Set ℕ) ⊆ ex)
    [Fintype (WindowPlace D ex)]
    (C : ∀ v : NumberField.FinitePlace F, CoefficientChoices v)
    (Tame : NumberField.FinitePlace F → F → ℕ → Prop)
    (source : ∀ w, Lemma41At (C w).placeJet (Tame w))
    (M : ∀ v : WindowPlace D ex, ∀ odd : (Q F).prime v.val≠2,
      SignedMinorInput D ((Q F).oddRealOrder v.val odd) ((Q F).prime v.val))
    (ram : ∀ v : WindowPlace D ex, ∀ odd : (Q F).prime v.val≠2,
      TameRatioWitness (Q F) D v.val odd (M v odd) Tame)
    (Rspec : ∀ u, MarkSpectralInput D ex (sharedDerivative (fun w => (C w).placeJet)) u)
    (D2 : ∀ (u : MarkIndex) (v : WindowPlace D ex),
      let der := sharedDerivative (fun w => (C w).placeJet)
      let Z := placeList D ex der
      let z := finalMark D u
      Z.p v=2 → -(17/4)*log 2 + 2*max (Z.rawLog v z.1) (Z.rawLog v z.2) ≤ der z v.val) :
    let m := progressionLogRoot q a (n 4)
    let o := log (oddComplement (windowProductNat n))
    let r := pivotLog (fun i => n i)
    ∃ B G : ℝ, G+B+m+(o-r)/12 ≤ 2*value q a n-0.7 ∧
      0.021*(m-r/2)-3*o/8-r/8 ≤ G ∧ -(17/4)*log 2 ≤ B := by
  let J (w : NumberField.FinitePlace F) := (C w).placeJet
  let der := sharedDerivative J
  let Z := placeList D ex der
  refine ⟨finalPivotMean D Z.terms.Bfun, finalPivotMean D Z.terms.Gfun, ?_, ?_, ?_⟩
  · exact actual_spectral_conjunct hn hx hit cp dv D ex der Rspec
  · exact actual_odd_at_places hn hx hit cp dv (Q F) D coh ex keep (actualJetValue J)
      (spectralChoiceDerivative J) Tame (bealFirstCoeff_from_lemma41 J Tame source) M ram
  · exact actual_dyadic_conjunct D ex der D2

end
end StrongRudin.FixedPivot.FontaineBridge
