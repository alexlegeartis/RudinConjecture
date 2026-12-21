import StrongRudin.DyadicJointWindow
import StrongRudin.FixedPivotOddLocalJetAssembly
import StrongRudin.FixedPivotOddLeafRamification

namespace StrongRudin.FixedPivot.FontaineSource
open Real FontaineBridge SpectralPaper NumberFieldWindow
open StrongRudin.Archimedean CanonicalRadicalField.JointDyadic OddHandoff OddLeafRamification
open scoped NumberField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

local instance jointWindowPrime {F : Type*} [Field F] [NumberField F] (v : V F) :
    Fact (NumberFieldWeights.p v).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local instance jointWindowNonunit {F : Type*} [Field F] [NumberField F] (v : V F) :
    Fact (¬ IsUnit (NumberFieldWeights.p v : 𝓞_ℂ_[NumberFieldWeights.p v])) :=
  ⟨cpInt_prime_nonunit (NumberFieldWeights.p v)⟩

local instance jointWindowGalois (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) :
    IsGalois ℚ (jointField n x) := (jointField n x).isGalois

theorem jointLifts_coherentSquare (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) :
    CoherentSquare (jointLifts n x) := by
  intro σ τ i j hA hB
  change radicalInclusion n x ((CanonicalRadicalField.lifts n x).z σ i) =
    radicalInclusion n x ((CanonicalRadicalField.lifts n x).z τ j)
  exact congrArg (radicalInclusion n x) (canonicalSquare n x σ τ i j hA hB)

/-- The signed-minor orders are derived at each actual place, in the
same joint field used by the spectral and dyadic estimates. -/
def jointOddSignedTable {q a : ℤ} {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (hq : q≠0) (hn : StrictMono n) (hx : ∀ i,0<x i) (hit : ∀ i,(x i)^2=a+q*n i)
    (cp : IsCoprime a q)
    (v : V (jointField n x)) (odd : (Q (jointField n x)).prime v ≠ 2) :
    SignedMinorInput (jointLifts n x)
      ((Q (jointField n x)).oddRealOrder v odd) ((Q (jointField n x)).prime v) :=
  GlobalFinitePlaces.signedMinorInputAt (jointLifts n x) v odd
    hq hn hx (pivotRoot_coprime cp hit) (fun k => by rw [hit,add_comm])

/-- Simultaneous fixed-pivot window estimates in the actual common
Galois field. The dyadic hypothesis is proved, and the only local
geometric input still exposed is the actual odd tame-witness family. -/
theorem joint_windowEstimates_of_leaf_witnesses
    {q a : ℤ} {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (hq : q≠0) (hn : StrictMono n) (hx : ∀ i,0<x i) (hit : ∀ i,(x i)^2=a+q*n i)
    (cp : IsCoprime a q) (dv : 8 ∣ q)
    (S : PublishedSpectralInputs (jointField n x))
    (B : LocalTameDerivativeSource (jointField n x))
    (ram :
      let D := jointLifts n x
      let Q₀ := Q (jointField n x)
      ∀ (v : WindowPlace D ↑(canonicalExtra D)) (odd : Q₀.prime v.val≠2),
        TameRatioWitness Q₀ D v.val odd (jointOddSignedTable hq hn hx hit cp v.val odd)
          ActualCompletion.TameInCp) :
    let m := progressionLogRoot q a (n 4)
    let o := log (oddComplement (windowProductNat n))
    let r := pivotLog (fun i => n i);
    ∃ B G : ℝ, G+B+m+(o-r)/12 ≤ 2*value q a n-0.7 ∧
      0.021*(m-r/2)-3*o/8-r/8 ≤ G ∧ -(17/4)*log 2 ≤ B := by
  exact (S.canonical (PublishedTameDerivative.ofLocal B)).windowEstimates
    hn hx hit cp dv (jointLifts n x) (jointLifts_coherentSquare n x)
    (fun v odd => jointOddSignedTable hq hn hx hit cp v.val odd) ram
    (Numeric.Concrete.Joint.joint_dyadic_D2 hn hx hit)

/-- The remaining odd obligations are now only the quadratic base and
a literal single fourth-root extension at the actual prime. -/
theorem joint_windowEstimates_of_odd_towers
    {q a : ℤ} {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (hq : q≠0) (hn : StrictMono n) (hx : ∀ i,0<x i) (hit : ∀ i,(x i)^2=a+q*n i)
    (cp : IsCoprime a q) (dv : 8 ∣ q)
    (S : PublishedSpectralInputs (jointField n x))
    (B : LocalTameDerivativeSource (jointField n x))
    (base : let D := jointLifts n x
      ∀ (v : WindowPlace D ↑(canonicalExtra D)), (Q (jointField n x)).prime v.val≠2 →
        BaseLaw D v.val)
    (fourth : let D := jointLifts n x
      ∀ (v : WindowPlace D ↑(canonicalExtra D)), (Q (jointField n x)).prime v.val≠2 →
        FourthStepLaw v.val) :
    let m := progressionLogRoot q a (n 4)
    let o := log (oddComplement (windowProductNat n))
    let r := pivotLog (fun i => n i);
    ∃ B G : ℝ, G+B+m+(o-r)/12 ≤ 2*value q a n-0.7 ∧
      0.021*(m-r/2)-3*o/8-r/8 ≤ G ∧ -(17/4)*log 2 ≤ B := by
  let D := jointLifts n x
  exact joint_windowEstimates_of_leaf_witnesses hq hn hx hit cp dv S B
    (fun v odd => tameRatioWitness_of_base_and_fourth D v.val odd
      (jointOddSignedTable hq hn hx hit cp v.val odd)
      (actualStart hn hx hit D) (base v odd) (fourth v odd))

end
end StrongRudin.FixedPivot.FontaineSource

#print axioms StrongRudin.FixedPivot.FontaineSource.jointLifts_coherentSquare
#print axioms StrongRudin.FixedPivot.FontaineSource.joint_windowEstimates_of_leaf_witnesses

#print axioms StrongRudin.FixedPivot.FontaineSource.joint_windowEstimates_of_odd_towers
