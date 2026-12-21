import StrongRudin.FixedPivotSpectralReady

namespace StrongRudin.FixedPivot.SpectralPaper
open Real FontaineBridge NumberFieldWindow StrongRudin.Archimedean
noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- Every place omitted by the literal retained window has a finite
unramified witness in the very same Cp used for the coefficient data. -/
theorem offRetained_tameInCp {ι : Type*} (coord : ι → F) (ex : Set ℕ)
    (keep : (↑(NumberFieldWeights.discrSupport F) : Set ℕ) ⊆ ex)
    {v : V F} (off : v ∉ (Q F).retainedPlaces coord ex) (t : F) :
    ActualCompletion.TameInCp v t 1 := by
  have h := (Q F).off_support_prime coord ex off
  exact ActualCompletion.tameInCp_of_absIndex_one v
    (NumberFieldWeights.e_eq_one_of_off_discrSupport v (fun hv => h.2 (keep hv))) t

variable [IsGalois ℚ F]

/-- The three spectral marks, with genuine omitted tame fields supplied
by the canonical completion. Every coefficient choice is at exactly
the inducing embedding used by the finite-field witness. Only the
external coefficient and spectral statements are inputs here. -/
def allMarkSpectralInputs_of_canonicalChoices {q a : ℤ} {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (C : ∀ v : V F, CoefficientChoices v)
    (hn : StrictMono n) (hx : ∀ i, 0<x i) (hit : ∀ i, (x i)^2=a+q*n i)
    (D : Lifts F n x) (ex : Set ℕ) [Fintype (WindowPlace D ex)]
    (keep : (↑(NumberFieldWeights.discrSupport F) : Set ℕ) ⊆ ex)
    (source : ∀ v, Lemma41At (C v).placeJet (ActualCompletion.TameInCp v))
    (read : SlotRead F) (L24 : Source24 (fun v => (C v).placeJet) read)
    (L21 : Source21 read (Real.eulerMascheroniConstant+log (2*Real.pi))) :
    ∀ u, MarkSpectralInput D ex (sharedDerivative (fun v => (C v).placeJet)) u :=
  allMarkSpectralInputs_of_discriminant (fun v => (C v).placeJet) hn hx hit D ex keep
    ActualCompletion.TameInCp source ActualCompletion.tameInCp_of_absIndex_one read L24 L21

end
end StrongRudin.FixedPivot.SpectralPaper

#print axioms StrongRudin.FixedPivot.SpectralPaper.offRetained_tameInCp
#print axioms StrongRudin.FixedPivot.SpectralPaper.allMarkSpectralInputs_of_canonicalChoices
