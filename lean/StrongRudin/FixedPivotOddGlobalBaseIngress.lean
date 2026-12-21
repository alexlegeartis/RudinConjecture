import StrongRudin.FixedPivotOddGlobalProvenance

namespace StrongRudin.FixedPivot.OddLeafRamification
open ActualCompletion FontaineBridge StrongRudin.Archimedean OddHandoff
open scoped NumberField StrongRudin.FixedPivot.ActualCompletion IntermediateField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
local instance baseGlobalPrime (v : NumberField.FinitePlace F) : Fact (prime v).Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

/-- Base existence is a purely global finite-field construction at the
prescribed prime; compatible completion and exact value group no longer
have to be supplied independently. -/
def GlobalBaseLaw {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} (D : Lifts F n x)
    (v : NumberField.FinitePlace F) : Prop :=
  ∀ u : PivotChoice, ∃ K : IntermediateField ℚ F,
    letI : NumberField K := NumberField.of_intermediateField K
    let e := NumberFieldWeights.e (restrictedPlace (K:=K) v)
    projectiveRatio (initialPairAt D u) ∈ K ∧ ¬prime v∣e ∧
      (OddSum.pivotVP n (prime v)≤1 → e=OddSum.pivotVP n (prime v)+1)

theorem baseLawWithProvenance_of_global {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (D : Lifts F n x) (v : NumberField.FinitePlace F)
    (base : GlobalBaseLaw D v) : BaseLawWithProvenance D v (GlobalProvenance v) := by
  intro u
  obtain ⟨K,mem,tame,small⟩ := base u
  let : NumberField K := NumberField.of_intermediateField K
  let e := NumberFieldWeights.e (restrictedPlace (K:=K) v)
  let A := restrictedIndexedField (K:=K) v tame
  refine ⟨e,A,?_,small,⟨K,mem,rfl,rfl⟩⟩
  change inducingEmbedding v (projectiveRatio (initialPairAt D u)) ∈
    restrictedCompletionImage (K:=K) v
  exact mem_restrictedCompletionImage v (⟨_,mem⟩:K)

end
end StrongRudin.FixedPivot.OddLeafRamification

#print axioms StrongRudin.FixedPivot.OddLeafRamification.baseLawWithProvenance_of_global
