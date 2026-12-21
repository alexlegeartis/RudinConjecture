import StrongRudin.FixedPivotJointWindowEstimates
import StrongRudin.FixedPivotOddGlobalBaseIngress

namespace StrongRudin.FixedPivot.FontaineSource
open Real FontaineBridge SpectralPaper NumberFieldWindow
open StrongRudin.Archimedean CanonicalRadicalField.JointDyadic OddHandoff OddLeafRamification
open scoped NumberField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

local instance globalBaseJointGalois (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) :
    IsGalois ℚ (jointField n x) := (jointField n x).isGalois

/-- The spectral, odd, and dyadic bounds hold simultaneously in the
canonical joint field. The only odd arithmetic input is a global
intermediate field containing each initial ratio, with the stated
absolute index at its contracted place. The two actual fourth-root
steps and the dyadic bound are proved, not additional inputs. -/
theorem joint_windowEstimates_of_global_base
    {q a : ℤ} {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (hq : q≠0) (hn : StrictMono n) (hx : ∀ i,0<x i) (hit : ∀ i,(x i)^2=a+q*n i)
    (cp : IsCoprime a q) (dv : 8 ∣ q)
    (S : PublishedSpectralInputs (jointField n x))
    (B : LocalTameDerivativeSource (jointField n x))
    (base : let D := jointLifts n x
      ∀ (v : WindowPlace D ↑(canonicalExtra D)), (Q (jointField n x)).prime v.val≠2 →
        GlobalBaseLaw D v.val) :
    let m := progressionLogRoot q a (n 4)
    let o := log (oddComplement (windowProductNat n))
    let r := pivotLog (fun i => n i);
    ∃ b G : ℝ, G+b+m+(o-r)/12 ≤ 2*value q a n-0.7 ∧
      0.021*(m-r/2)-3*o/8-r/8 ≤ G ∧ -(17/4)*log 2 ≤ b := by
  let D := jointLifts n x
  exact joint_windowEstimates_of_leaf_witnesses hq hn hx hit cp dv S B
    (fun v odd => tameRatioWitness_with_provenance D v.val odd
      (jointOddSignedTable hq hn hx hit cp v.val odd)
      (actualStart hn hx hit D) (GlobalProvenance v.val)
      (baseLawWithProvenance_of_global D v.val (base v odd))
      (fourthStep_with_globalProvenance v.val odd))

end
end StrongRudin.FixedPivot.FontaineSource

#print axioms StrongRudin.FixedPivot.FontaineSource.joint_windowEstimates_of_global_base
