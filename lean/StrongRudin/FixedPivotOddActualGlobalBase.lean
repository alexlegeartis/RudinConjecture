import StrongRudin.FixedPivotOddPhysicalBase
import StrongRudin.FixedPivotOddActualFourSquares

namespace StrongRudin.FixedPivot.OddLeafRamification
open ActualCompletion StrongRudin.Archimedean
open scoped NumberField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]

local instance actualBasePrime (v : NumberField.FinitePlace F) : Fact (prime v).Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

/-- The actual adjoined tuple is the identity-ordered physical tuple
from the given lifts at the greatest pivot, not a freshly chosen tuple. -/
theorem actualFourPhysicalRadicalIndexLaw
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} (hn : StrictMono n)
    (D : Lifts F n x) (v : NumberField.FinitePlace F) (odd : prime v ≠ 2) :
    FourPhysicalRadicalIndexLaw D v :=
  actualFourSquareAdjunction v odd (OddSum.pivotDistance n) (physicalPivotRadical D)
    (fun i => ((physicalPivotDistances hn).1 i).ne') (physicalPivotRadical_sq D hn)

/-- The global base law now follows for every exact indexed initial
projective value at the original given odd finite place. -/
theorem actualGlobalBaseLaw
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} (hn : StrictMono n)
    (D : Lifts F n x) (v : NumberField.FinitePlace F) (odd : prime v ≠ 2) :
    GlobalBaseLaw D v :=
  globalBaseLaw_of_fourPhysicalRadicals D v (actualFourPhysicalRadicalIndexLaw hn D v odd)

open FontaineBridge in
/-- Actual base data in the completion, with the same global
intermediate field retained for the subsequent fourth-root stages. -/
theorem actualOddBaseLawWithGlobalProvenance
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} (hn : StrictMono n)
    (D : Lifts F n x) (v : NumberField.FinitePlace F) (odd : prime v ≠ 2) :
    BaseLawWithProvenance D v (GlobalProvenance v) :=
  baseLawWithProvenance_of_global D v (actualGlobalBaseLaw hn D v odd)

end
end StrongRudin.FixedPivot.OddLeafRamification

#print axioms StrongRudin.FixedPivot.OddLeafRamification.actualFourPhysicalRadicalIndexLaw
#print axioms StrongRudin.FixedPivot.OddLeafRamification.actualGlobalBaseLaw
#print axioms StrongRudin.FixedPivot.OddLeafRamification.actualOddBaseLawWithGlobalProvenance
