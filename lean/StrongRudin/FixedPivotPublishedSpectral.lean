import StrongRudin.FixedPivotActualSlotRead
import StrongRudin.CanonicalRadicalNumberField

namespace StrongRudin.FixedPivot.FontaineSource
open Real FontaineBridge SpectralPaper NumberFieldWindow StrongRudin.Archimedean
open scoped NumberField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
local instance sourceFinalPrime (v : V F) : Fact (NumberFieldWeights.p v).Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local notation "p[" v "]" => NumberFieldWeights.p v
local instance sourceFinalPrimeNonunit (v : V F) :
    Fact (¬ IsUnit (NumberFieldWeights.p v : 𝓞_ℂ_[NumberFieldWeights.p v])) :=
  ⟨cpInt_prime_nonunit (NumberFieldWeights.p v)⟩
local instance canonicalRadicalGalois (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) :
    IsGalois ℚ (CanonicalRadicalField.field n x) :=
  (CanonicalRadicalField.field n x).isGalois

/-- Precisely the two outstanding spectral-paper statements.
Lemma 2.2 supplies attained minima and Lemma 2.4 their rational
order-two sum. Theorem 2.1 is stated only for the already defined
same literal reader on the stable one-interval data. -/
structure PublishedSpectralInputs (F : Type*) [Field F] [NumberField F] [IsGalois ℚ F] : Prop where
  actualPivots : RationalSlotSource24 (F:=F)
  stableHeight : Source21 (actualSlotRead (F:=F)) (Real.eulerMascheroniConstant+log (2*Real.pi))

/-- The remaining Beal Lemma 4.1 input isolated from the spectral
paper, on the same global image and literal algebraic coefficient.
This input is only the tame derivative theorem, not an odd aggregate
inequality, not an off-window assumption, and not a dyadic bound. -/
def PublishedTameDerivative (F : Type*) [Field F] [NumberField F] : Prop :=
  ∀ (v : V F) (t : F) (e : ℕ) (δ : CpAt v),
    t≠0 → ‖ActualCompletion.inducingEmbedding v t‖≤1 → 0<e →
    ActualCompletion.TameInCp v t e → (actualBaseSlot v).IsFirst t δ →
    (((-log ‖ActualCompletion.inducingEmbedding v t‖)-log (p[v]:ℝ):ℝ):WithTop ℝ)
      ≤ ActualPadicChart.ν p[v] δ ∧
    ((((e:ℝ)⁻¹-1)*log (p[v]:ℝ):ℝ):WithTop ℝ) ≤ ActualPadicChart.ν p[v] δ

theorem PublishedSpectralInputs.canonical [IsGalois ℚ F]
    (S : PublishedSpectralInputs F) (B : PublishedTameDerivative F) :
    CanonicalSource (fun v : V F => actualBaseSlot v)
      ActualCompletion.TameInCp (actualSlotRead (F:=F)) :=
  (sourceInputs_with_literal_reader (F:=F) B S.actualPivots S.stableHeight).canonical

/-- Instantiation on the explicit finite Galois radical field of the
hit data. No F, D, reader, derivative or per-mark input is supplied
by the caller. No odd-table or dyadic derivative proof is used. -/
theorem radical_spectral_only
    {q a : ℤ} {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0<x i) (hit : ∀ i, (x i)^2=a+q*n i)
    (cp : IsCoprime a q) (dv : 8 ∣ q)
    (S : PublishedSpectralInputs (CanonicalRadicalField.field n x))
    (B : PublishedTameDerivative (CanonicalRadicalField.field n x)) :
    let D := CanonicalRadicalField.lifts n x
    letI := canonicalWindowFintype hn hx hit D
    let der := sharedDerivative (fun w => (actualBaseSlot w).coeffChoices.placeJet)
    let Z := placeList D ↑(canonicalExtra D) der
    finalPivotMean D Z.terms.Gfun + finalPivotMean D Z.terms.Bfun +
      progressionLogRoot q a (n 4) + (log (oddComplement (windowProductNat n)) -
          pivotLog (fun i => n i))/12 ≤ 2*value q a n-0.7 := by
  let D := CanonicalRadicalField.lifts n x
  let fin := canonicalWindowFintype hn hx hit D
  exact @actual_spectral_conjunct (CanonicalRadicalField.field n x) _ _ n x q a
    hn hx hit cp dv D ↑(canonicalExtra D)
    (sharedDerivative (fun w => (actualBaseSlot w).coeffChoices.placeJet)) fin
    ((S.canonical B).inputs hn hx hit D)

end
end StrongRudin.FixedPivot.FontaineSource

#print axioms StrongRudin.FixedPivot.FontaineSource.PublishedSpectralInputs.canonical
#print axioms StrongRudin.FixedPivot.FontaineSource.radical_spectral_only
