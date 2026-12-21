import StrongRudin.DyadicContractedPlace
import StrongRudin.DyadicScalarEmbedding
import StrongRudin.FixedPivotOddLeafRamification

namespace StrongRudin.FixedPivot.ActualCompletion
open StrongRudin.Numeric StrongRudin.Numeric.Concrete IsDedekindDomain
open scoped NumberField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
variable [Algebra K F]
variable (v : NumberField.FinitePlace F)

local instance contractedPRad (v : NumberField.FinitePlace F) : Fact (prime v).Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

/-- The actual finite place of the subfield obtained by contraction. -/
def restrictedPlace : NumberField.FinitePlace K :=
  NumberField.FinitePlace.mk (contractFinitePlace (K:=K) v)

theorem restrictedPlace_liesOver :
    v.maximalIdeal.asIdeal.LiesOver (restrictedPlace (K:=K) v).maximalIdeal.asIdeal := by
  rw [restrictedPlace,NumberField.FinitePlace.maximalIdeal_mk]
  exact finitePlace_liesOver_contraction (K:=K) v

theorem restrictedPlace_prime : prime (restrictedPlace (K:=K) v) = prime v := by
  unfold prime NumberFieldWeights.p GlobalFinitePlaces.rationalPrime
  congr 2
  unfold GlobalFinitePlaces.contractedIdeal restrictedPlace contractFinitePlace
  rw [NumberField.FinitePlace.maximalIdeal_mk]
  change (v.maximalIdeal.asIdeal.under (𝓞 K)).under ℤ = v.maximalIdeal.asIdeal.under ℤ
  rw [Ideal.under_under]

/-- The completion of the actual contracted field mapped into the
ambient completion, and no other choice of embedding. -/
def restrictedCompletedMap : localF (restrictedPlace (K:=K) v) →+* localF v := by
  let : v.maximalIdeal.asIdeal.LiesOver (restrictedPlace (K:=K) v).maximalIdeal.asIdeal :=
    restrictedPlace_liesOver v
  exact completedMap (restrictedPlace (K:=K) v).maximalIdeal v.maximalIdeal

theorem restrictedCompletedMap_continuous :
    Continuous (restrictedCompletedMap (K:=K) v) := by
  let : v.maximalIdeal.asIdeal.LiesOver (restrictedPlace (K:=K) v).maximalIdeal.asIdeal :=
    restrictedPlace_liesOver v
  exact completedMap_continuous (restrictedPlace (K:=K) v).maximalIdeal v.maximalIdeal

theorem restrictedCompletedMap_algebraMap (x : K) :
    restrictedCompletedMap (K:=K) v (algebraMap K (localF (restrictedPlace (K:=K) v)) x) =
      algebraMap F (localF v) (algebraMap K F x) := by
  let : v.maximalIdeal.asIdeal.LiesOver (restrictedPlace (K:=K) v).maximalIdeal.asIdeal :=
    restrictedPlace_liesOver v
  exact completedMap_algebraMap (restrictedPlace (K:=K) v).maximalIdeal v.maximalIdeal x

/-- Transported p-adic scalar map for the actual contracted place. -/
def restrictedScalars : pQ v →+* localF (restrictedPlace (K:=K) v) :=
  (padicBaseHom (restrictedPlace (K:=K) v)).comp
    (padicPrimeCongr (restrictedPlace_prime (K:=K) v).symm).toRingHom

theorem restrictedCompletedMap_scalars :
    (restrictedCompletedMap (K:=K) v).comp (restrictedScalars (K:=K) v) = padicBaseHom v := by
  let f := (restrictedCompletedMap (K:=K) v).comp (restrictedScalars (K:=K) v)
  let g := padicBaseHom v
  have hf : Continuous f := (restrictedCompletedMap_continuous (K:=K) v).comp
    ((padicBaseHom_continuous (restrictedPlace (K:=K) v)).comp
      (padicPrimeCongr_continuous (restrictedPlace_prime (K:=K) v).symm))
  have hg : Continuous g := padicBaseHom_continuous v
  have E : (f:pQ v→localF v)=(g:pQ v→localF v) :=
    (Padic.denseRange_ratCast (prime v)).equalizer hf hg (by
      funext x
      change f (x:pQ v)=g (x:pQ v)
      rw [map_ratCast,map_ratCast])
  exact RingHom.ext (congrFun E)

@[instance_reducible]
def restrictedLocalAlgebra : Algebra (pQ v) (localF (restrictedPlace (K:=K) v)) :=
  (restrictedScalars (K:=K) v).toAlgebra

def restrictedCompletionToCp :
    letI : Algebra (pQ v) (localF (restrictedPlace (K:=K) v)) := restrictedLocalAlgebra (K:=K) v
    localF (restrictedPlace (K:=K) v) →ₐ[pQ v] pC v := by
  letI : Algebra (pQ v) (localF (restrictedPlace (K:=K) v)) := restrictedLocalAlgebra (K:=K) v
  let f : localF (restrictedPlace (K:=K) v) →ₐ[pQ v] localF v :=
    { restrictedCompletedMap (K:=K) v with
      commutes' := fun x => DFunLike.congr_fun (restrictedCompletedMap_scalars (K:=K) v) x }
  exact (completionToCp v).comp f

theorem restrictedCompletionToCp_algebraMap (x : K) :
    restrictedCompletionToCp (K:=K) v (algebraMap K (localF (restrictedPlace (K:=K) v)) x) =
      inducingEmbedding v (algebraMap K F x) := by
  change completionToCp v (restrictedCompletedMap (K:=K) v
    (algebraMap K (localF (restrictedPlace (K:=K) v)) x)) = _
  rw [restrictedCompletedMap_algebraMap,completionToCp_algebraMap]

theorem restrictedLocalFinite :
    letI : Algebra (pQ v) (localF (restrictedPlace (K:=K) v)) := restrictedLocalAlgebra (K:=K) v
    Module.Finite (pQ v) (localF (restrictedPlace (K:=K) v)) := by
  let u := restrictedPlace (K:=K) v
  let h := padicPrimeCongr (restrictedPlace_prime (K:=K) v).symm
  let : Algebra (pQ v) (pQ u) := h.toRingHom.toAlgebra
  let : Algebra (pQ v) (localF u) := restrictedLocalAlgebra (K:=K) v
  let : IsScalarTower (pQ v) (pQ u) (localF u) :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let : Module.Finite (pQ v) (pQ u) :=
    Module.Finite.of_surjective (Algebra.linearMap (pQ v) (pQ u)) h.surjective
  exact Module.Finite.trans (pQ u) (localF u)

def restrictedCompletionImage : IntermediateField (pQ v) (pC v) :=
  letI : Algebra (pQ v) (localF (restrictedPlace (K:=K) v)) := restrictedLocalAlgebra (K:=K) v
  (restrictedCompletionToCp (K:=K) v).fieldRange

theorem restrictedCompletionImage_finite :
    Module.Finite (pQ v) (restrictedCompletionImage (K:=K) v) := by
  let : Algebra (pQ v) (localF (restrictedPlace (K:=K) v)) := restrictedLocalAlgebra (K:=K) v
  let : Module.Finite (pQ v) (localF (restrictedPlace (K:=K) v)) :=
    restrictedLocalFinite (K:=K) v
  exact Module.Finite.of_surjective
    (restrictedCompletionToCp (K:=K) v).equivFieldRange.toLinearMap
    (restrictedCompletionToCp (K:=K) v).equivFieldRange.surjective

theorem mem_restrictedCompletionImage (x : K) :
    inducingEmbedding v (algebraMap K F x) ∈ restrictedCompletionImage (K:=K) v := by
  change ∃ y, restrictedCompletionToCp (K:=K) v y = _
  exact ⟨algebraMap K (localF (restrictedPlace (K:=K) v)) x,
    restrictedCompletionToCp_algebraMap v x⟩

#print axioms restrictedCompletionImage_finite
#print axioms mem_restrictedCompletionImage

/-- The compatible inclusion and the subfield's canonical embedding
can differ in their images, but have the exact same scalar norm.
Equality follows by continuity from the dense global subfield. -/
theorem restrictedCompletionToCp_norm (x : localF (restrictedPlace (K:=K) v)) :
    ‖restrictedCompletionToCp (K:=K) v x‖ = ‖completionToCp (restrictedPlace (K:=K) v) x‖ := by
  let u := restrictedPlace (K:=K) v
  let f := fun x : localF u => ‖restrictedCompletionToCp (K:=K) v x‖
  let g := fun x : localF u => ‖completionToCp u x‖
  have hf : Continuous f := continuous_norm.comp
    ((completionToCp_continuous v).comp (restrictedCompletedMap_continuous (K:=K) v))
  have hg : Continuous g := continuous_norm.comp (completionToCp_continuous u)
  let : v.maximalIdeal.asIdeal.LiesOver u.maximalIdeal.asIdeal := restrictedPlace_liesOver v
  have eq : f = g := (u.maximalIdeal.denseRange_algebraMap K).equalizer hf hg (by
    funext a
    change ‖restrictedCompletionToCp (K:=K) v (algebraMap K (localF u) a)‖ =
      ‖completionToCp u (algebraMap K (localF u) a)‖
    rw [restrictedCompletionToCp_algebraMap,completionToCp_algebraMap]
    by_cases ha : a=0
    · simp [ha]
    · have Ha := (map_ne_zero (algebraMap K F)).mpr ha
      apply Real.log_injOn_pos
        (norm_pos_iff.mpr ((map_ne_zero (inducingEmbedding v)).mpr Ha))
        (norm_pos_iff.mpr ((map_ne_zero (inducingEmbedding u)).mpr ha))
      rw [inducingEmbedding_normalized v Ha,inducingEmbedding_normalized u ha]
      exact NumberFieldWeights.normalized_restrict_tower u v ha)
  exact congrFun eq x

theorem restrictedCompletionImage_valueGroup (r : ℝ) :
    (∃ x : pC v, x∈restrictedCompletionImage (K:=K) v ∧ x≠0 ∧ -Real.log ‖x‖=r) ↔
    ∃ k : ℤ, r=(k:ℝ)/(NumberFieldWeights.e (restrictedPlace (K:=K) v):ℝ)*Real.log (prime v:ℝ) := by
  let u := restrictedPlace (K:=K) v
  let : Algebra (pQ v) (localF u) := restrictedLocalAlgebra (K:=K) v
  have hp : prime u = prime v := restrictedPlace_prime (K:=K) v
  constructor
  · rintro ⟨z,hz,hz0,hr⟩
    obtain ⟨x,rfl⟩ : ∃ x, restrictedCompletionToCp (K:=K) v x=z :=
      AlgHom.mem_fieldRange.mp hz
    have hx : x≠0 := fun h => hz0 (by rw [h,map_zero])
    have mem : completionToCp u x ∈ completionImage u :=
      AlgHom.mem_fieldRange.mpr ⟨x,rfl⟩
    have val : -Real.log ‖completionToCp u x‖=r :=
      (congrArg (fun R : ℝ => -Real.log R) (restrictedCompletionToCp_norm v x)).symm.trans hr
    have H := (completionImage_valueGroup u r).mp
      ⟨_,mem,(map_ne_zero (completionToCp u)).mpr hx,val⟩
    simpa only [hp] using H
  · intro H
    obtain ⟨z,hz,hz0,hr⟩ := (completionImage_valueGroup u r).mpr (by simpa only [hp] using H)
    obtain ⟨x,rfl⟩ : ∃ x, completionToCp u x=z := AlgHom.mem_fieldRange.mp hz
    have hx : x≠0 := fun h => hz0 (by rw [h,map_zero])
    exact ⟨restrictedCompletionToCp (K:=K) v x,AlgHom.mem_fieldRange.mpr ⟨x,rfl⟩,
      (map_ne_zero (restrictedCompletionToCp (K:=K) v)).mpr hx,
      (congrArg (fun R : ℝ => -Real.log R) (restrictedCompletionToCp_norm v x)).trans hr⟩

/-- With the exact same embedding, an odd number-field ramification
index prime to p is an IndexedField for the original ambient place. -/
def restrictedIndexedField (htame : ¬prime v∣NumberFieldWeights.e (restrictedPlace (K:=K) v)) :
    OddLeafRamification.IndexedField v (NumberFieldWeights.e (restrictedPlace (K:=K) v)) where
  E := restrictedCompletionImage (K:=K) v
  finite := restrictedCompletionImage_finite (K:=K) v
  positive := NumberFieldWeights.e_pos _
  tame := htame
  values := restrictedCompletionImage_valueGroup (K:=K) v

#print axioms restrictedCompletionToCp_norm
#print axioms restrictedCompletionImage_valueGroup
#print axioms restrictedIndexedField

end
end StrongRudin.FixedPivot.ActualCompletion

#print axioms StrongRudin.FixedPivot.ActualCompletion.restrictedPlace_prime
#print axioms StrongRudin.FixedPivot.ActualCompletion.restrictedCompletionToCp_algebraMap
