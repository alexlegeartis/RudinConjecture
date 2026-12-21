import StrongRudin.FixedPivotOddRestrictedArithmetic

namespace StrongRudin.FixedPivot.OddLeafRamification
open scoped NumberField IntermediateField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- Adjoin the specified global element within the one ambient field.
The result is again an intermediate field over Q. -/
def globalSimpleAdjoin (K : IntermediateField ℚ F) (t : F) : IntermediateField ℚ F :=
  K⟮t⟯.restrictScalars ℚ

theorem globalSimpleAdjoin_le (K : IntermediateField ℚ F) (t : F) :
    K ≤ globalSimpleAdjoin K t := by
  intro x hx
  exact K⟮t⟯.algebraMap_mem (⟨x,hx⟩:K)

def globalSimpleAdjoin_inclusion (K : IntermediateField ℚ F) (t : F) :
    K →ₐ[ℚ] globalSimpleAdjoin K t :=
  IntermediateField.inclusion (globalSimpleAdjoin_le K t)

@[instance_reducible]
def globalSimpleAdjoinAlgebra (K : IntermediateField ℚ F) (t : F) : Algebra K (globalSimpleAdjoin K t) :=
  (globalSimpleAdjoin_inclusion K t).toRingHom.toAlgebra

theorem globalSimpleAdjoinTower (K : IntermediateField ℚ F) (t : F) :
    letI : Algebra K (globalSimpleAdjoin K t) := globalSimpleAdjoinAlgebra K t
    IsScalarTower K (globalSimpleAdjoin K t) F := by
  let : Algebra K (globalSimpleAdjoin K t) := globalSimpleAdjoinAlgebra K t
  exact IsScalarTower.of_algebraMap_eq (fun _ => rfl)

def globalSimpleAdjoin_gen (K : IntermediateField ℚ F) (t : F) : globalSimpleAdjoin K t := by
  refine ⟨t,?_⟩
  change t∈K⟮t⟯
  exact IntermediateField.subset_adjoin K ({t}:Set F) (Set.mem_singleton t)

theorem globalSimpleAdjoin_gen_eq (K : IntermediateField ℚ F) (t : F) :
    algebraMap (globalSimpleAdjoin K t) F (globalSimpleAdjoin_gen K t)=t := rfl

theorem globalSimpleAdjoin_monogenic (K : IntermediateField ℚ F) (t : F) :
    letI : Algebra K (globalSimpleAdjoin K t) := globalSimpleAdjoinAlgebra K t
    K⟮globalSimpleAdjoin_gen K t⟯=⊤ := by
  let L := globalSimpleAdjoin K t
  let : Algebra K L := globalSimpleAdjoinAlgebra K t
  let : IsScalarTower K L F := globalSimpleAdjoinTower K t
  let j := IsScalarTower.toAlgHom K L F
  apply IntermediateField.map_injective j
  rw [IntermediateField.adjoin_map,Set.image_singleton,← AlgHom.fieldRange_eq_map]
  have R : j.fieldRange = K⟮t⟯ := by
    ext y
    constructor
    · rintro ⟨x,rfl⟩
      exact x.property
    · intro hy
      exact ⟨⟨y,hy⟩,rfl⟩
  rw [R]
  rfl

end
end StrongRudin.FixedPivot.OddLeafRamification

#print axioms StrongRudin.FixedPivot.OddLeafRamification.globalSimpleAdjoin_monogenic
