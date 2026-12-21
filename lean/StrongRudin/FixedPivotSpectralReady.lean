import StrongRudin.FixedPivotDiscriminantSupport
import StrongRudin.FixedPivotSpectralMass
import StrongRudin.FixedPivotSpectralConstants

namespace StrongRudin.FixedPivot.SpectralPaper
open Real FontaineBridge NumberFieldWindow StrongRudin.Archimedean
noncomputable section

variable {F : Type*} [Field F] [NumberField F] [IsGalois ℚ F]

/-- Once the finite list retains the discriminant primes, the remaining
outside-place condition is just the interpretation of the source's
tame input on a genuine unramified completion. The numeric correction
and normalization of every paper mass are proved here, not external. -/
def allMarkSpectralInputs_of_discriminant {q a : ℤ} {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (J : ∀ v : V F, PlaceJet v)
    (hn : StrictMono n) (hx : ∀ i, 0<x i) (hit : ∀ i, (x i)^2=a+q*n i)
    (D : Lifts F n x) (ex : Set ℕ) [Fintype (WindowPlace D ex)]
    (keep : (↑(NumberFieldWeights.discrSupport F) : Set ℕ) ⊆ ex)
    (Tame : V F → F → ℕ → Prop) (source : ∀ v, Lemma41At (J v) (Tame v))
    (unramifiedTame : ∀ v : V F, NumberFieldWeights.e v=1 → ∀ t : F, Tame v t 1)
    (read : SlotRead F) (L24 : Source24 J read)
    (L21 : Source21 read (Real.eulerMascheroniConstant+log (2*Real.pi))) :
    ∀ u, MarkSpectralInput D ex (sharedDerivative J) u := by
  apply allMarkSpectralInputs_from_paper J hn hx hit D ex Tame source read L24
    (Real.eulerMascheroniConstant+log (2*Real.pi)) L21 actualGammaLower actual_paperMass_eq
  intro v _ hnex t
  exact unramifiedTame v (NumberFieldWeights.e_eq_one_of_off_discrSupport v (fun hv => hnex (keep hv))) t

end
end StrongRudin.FixedPivot.SpectralPaper

#print axioms StrongRudin.FixedPivot.SpectralPaper.allMarkSpectralInputs_of_discriminant
