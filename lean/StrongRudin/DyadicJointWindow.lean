import StrongRudin.DyadicGlobalPointwise
import StrongRudin.CanonicalJointDyadicField

namespace StrongRudin.Numeric.Concrete
open StrongRudin.Archimedean StrongRudin.FixedPivot
open FontaineSource FontaineBridge NumberFieldWindow
open scoped NumberField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
local instance windowDyadicPrime (v : NumberField.FinitePlace F) :
    Fact (ActualCompletion.prime v).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local instance windowDyadicNonunit (v : NumberField.FinitePlace F) :
    Fact (¬ IsUnit (ActualCompletion.prime v : 𝓞_ℂ_[ActualCompletion.prime v])) :=
  ⟨cpInt_prime_nonunit (ActualCompletion.prime v)⟩

/-- The exact D2 binder used by CanonicalSource.windowEstimates, proven
on the same place list with the canonical Fontaine representatives. -/
theorem actual_dyadic_D2_for_window
    (ζ α : F) (hζ : ζ^4 = -1) (hα : α^2-α-1=0)
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ i,0<x i) (hit : ∀ i, (x i)^2=a+q*n i)
    (D : Lifts F n x) (m : MarkIndex) (v : WindowPlace D ↑(canonicalExtra D)) :
    let der := sharedDerivative (fun w => (actualBaseSlot w).coeffChoices.placeJet)
    let Z := placeList D ↑(canonicalExtra D) der
    let z := finalMark D m;
    Z.p v=2 → -(17/4)*Real.log 2+2*max (Z.rawLog v z.1) (Z.rawLog v z.2) ≤ der z v.val := by
  dsimp only
  intro hp
  exact actual_dyadic_D2 ζ α hζ hα hn hx hit D m v.val hp

namespace Joint
open CanonicalRadicalField.JointDyadic

/-- In the one joint Galois field the dyadic hypothesis is discharged
for every mark and retained finite place, with no supplied field data. -/
theorem joint_dyadic_D2 {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ i,0<x i) (hit : ∀ i, (x i)^2=a+q*n i)
    (m : MarkIndex)
    (v : WindowPlace (jointLifts n x) ↑(canonicalExtra (jointLifts n x))) :
    let D := jointLifts n x
    let der := sharedDerivative (fun w => (actualBaseSlot w).coeffChoices.placeJet)
    let Z := placeList D ↑(canonicalExtra D) der
    let z := finalMark D m;
    Z.p v=2 → -(17/4)*Real.log 2+2*max (Z.rawLog v z.1) (Z.rawLog v z.2) ≤ der z v.val :=
  actual_dyadic_D2_for_window (zeta n x) (alpha n x)
    (zeta_fourth n x) (alpha_poly n x) hn hx hit (jointLifts n x) m v

end Joint
end
end StrongRudin.Numeric.Concrete

#print axioms StrongRudin.Numeric.Concrete.actual_dyadic_D2_for_window
#print axioms StrongRudin.Numeric.Concrete.Joint.joint_dyadic_D2
