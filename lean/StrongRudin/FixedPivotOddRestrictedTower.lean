import StrongRudin.FixedPivotOddRestrictedCompletion

namespace StrongRudin.FixedPivot.ActualCompletion
open StrongRudin.Numeric.Concrete IsDedekindDomain
open scoped NumberField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

variable {K M F : Type*} [Field K] [Field M] [Field F]
variable [NumberField K] [NumberField M] [NumberField F]
variable [Algebra K M] [Algebra M F] [Algebra K F] [IsScalarTower K M F]
variable (v : NumberField.FinitePlace F)

local instance towerRestrictedPrime (v : NumberField.FinitePlace F) : Fact (prime v).Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

theorem restrictedPlace_tower_liesOver :
    (restrictedPlace (K:=M) v).maximalIdeal.asIdeal.LiesOver
      (restrictedPlace (K:=K) v).maximalIdeal.asIdeal := by
  constructor
  simp only [restrictedPlace, NumberField.FinitePlace.maximalIdeal_mk, contractFinitePlace]
  change v.maximalIdeal.asIdeal.under (𝓞 K) =
    (v.maximalIdeal.asIdeal.under (𝓞 M)).under (𝓞 K)
  rw [Ideal.under_under]

def restrictedTowerMap :
    localF (restrictedPlace (K:=K) v) →+* localF (restrictedPlace (K:=M) v) := by
  let : (restrictedPlace (K:=M) v).maximalIdeal.asIdeal.LiesOver
      (restrictedPlace (K:=K) v).maximalIdeal.asIdeal := restrictedPlace_tower_liesOver v
  exact completedMap (restrictedPlace (K:=K) v).maximalIdeal (restrictedPlace (K:=M) v).maximalIdeal

theorem restrictedTowerMap_continuous :
    Continuous (restrictedTowerMap (K:=K) (M:=M) v) := by
  let : (restrictedPlace (K:=M) v).maximalIdeal.asIdeal.LiesOver
      (restrictedPlace (K:=K) v).maximalIdeal.asIdeal := restrictedPlace_tower_liesOver v
  exact completedMap_continuous (restrictedPlace (K:=K) v).maximalIdeal
    (restrictedPlace (K:=M) v).maximalIdeal

theorem restrictedTowerMap_algebraMap (x : K) :
    restrictedTowerMap (K:=K) (M:=M) v
      (algebraMap K (localF (restrictedPlace (K:=K) v)) x) =
    algebraMap M (localF (restrictedPlace (K:=M) v)) (algebraMap K M x) := by
  let : (restrictedPlace (K:=M) v).maximalIdeal.asIdeal.LiesOver
      (restrictedPlace (K:=K) v).maximalIdeal.asIdeal := restrictedPlace_tower_liesOver v
  exact completedMap_algebraMap (restrictedPlace (K:=K) v).maximalIdeal
    (restrictedPlace (K:=M) v).maximalIdeal x

theorem restrictedCompletedMap_comp_tower :
    (restrictedCompletedMap (K:=M) v).comp (restrictedTowerMap (K:=K) (M:=M) v) =
      restrictedCompletedMap (K:=K) v := by
  let u := restrictedPlace (K:=K) v
  let f := (restrictedCompletedMap (K:=M) v).comp (restrictedTowerMap (K:=K) (M:=M) v)
  let g := restrictedCompletedMap (K:=K) v
  have hf : Continuous f := (restrictedCompletedMap_continuous (K:=M) v).comp
    (restrictedTowerMap_continuous (K:=K) (M:=M) v)
  have hg : Continuous g := restrictedCompletedMap_continuous (K:=K) v
  have e : (f:localF u→localF v) = (g:localF u→localF v) :=
    (u.maximalIdeal.denseRange_algebraMap K).equalizer hf hg (by
      funext a
      change restrictedCompletedMap (K:=M) v
        (restrictedTowerMap (K:=K) (M:=M) v (algebraMap K (localF u) a)) =
        restrictedCompletedMap (K:=K) v (algebraMap K (localF u) a)
      rw [restrictedTowerMap_algebraMap,restrictedCompletedMap_algebraMap,
          restrictedCompletedMap_algebraMap,← IsScalarTower.algebraMap_apply K M F])
  exact RingHom.ext (congrFun e)

/-- Each selected restricted completion is a genuine subfield of the
same ambient Cp, and the compatible tower preserves inclusions. -/
theorem restrictedCompletionImage_tower_le :
    restrictedCompletionImage (K:=K) v ≤ restrictedCompletionImage (K:=M) v := by
  let u := restrictedPlace (K:=K) v
  let w := restrictedPlace (K:=M) v
  let : Algebra (pQ v) (localF u) := restrictedLocalAlgebra (K:=K) v
  let : Algebra (pQ v) (localF w) := restrictedLocalAlgebra (K:=M) v
  intro z hz
  obtain ⟨x,rfl⟩ : ∃ x, restrictedCompletionToCp (K:=K) v x=z :=
    AlgHom.mem_fieldRange.mp hz
  apply AlgHom.mem_fieldRange.mpr
  refine ⟨restrictedTowerMap (K:=K) (M:=M) v x,?_⟩
  change completionToCp v ((restrictedCompletedMap (K:=M) v)
    (restrictedTowerMap (K:=K) (M:=M) v x)) =
      completionToCp v (restrictedCompletedMap (K:=K) v x)
  exact congrArg (completionToCp v)
    (DFunLike.congr_fun (restrictedCompletedMap_comp_tower (K:=K) (M:=M) v) x)

end
end StrongRudin.FixedPivot.ActualCompletion

#print axioms StrongRudin.FixedPivot.ActualCompletion.restrictedPlace_tower_liesOver
#print axioms StrongRudin.FixedPivot.ActualCompletion.restrictedCompletionImage_tower_le
