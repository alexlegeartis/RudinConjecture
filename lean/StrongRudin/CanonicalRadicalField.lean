import StrongRudin.FiniteRadicalChoices
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Galois.GaloisClosure

namespace StrongRudin.Archimedean
namespace CanonicalRadicalField
noncomputable section

abbrev Qbar := AlgebraicClosure ℚ

local instance closureAlgebra : Algebra ℚ Qbar :=
  @AlgebraicClosure.instAlgebra ℚ inferInstance ℚ inferInstance (Algebra.id ℚ)

local instance closureGalois : IsGalois ℚ Qbar :=
  { to_normal := IsAlgClosure.normal ℚ Qbar
    to_isSeparable := IsAlgClosure.separable ℚ Qbar }

/-- Choose roots only in the ambient algebraic closure. The data structure
retains just the finite list that is subsequently restricted. -/
def choices (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) :
    FiniteRadicalChoices Qbar n x := by
  let hs : ∀ a : Qbar, ∃ r : Qbar, r^2 = a :=
    fun a => IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < (2:ℕ))
  let hq : ∀ a : Qbar, ∃ r : Qbar, r^4 = a :=
    fun a => IsAlgClosed.exists_pow_nat_eq a (by decide : 0 < (4:ℕ))
  exact FiniteRadicalChoices.ofRootChoice
    (fun a => (hs a).choose) (fun a => (hq a).choose)
    (fun a => (hs a).choose_spec) (fun a => (hq a).choose_spec) n x

/-- The least finite Galois subextension of Qbar containing the chosen
finite radical support; not the whole ambient algebraic closure. -/
def field (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) :
    FiniteGaloisIntermediateField ℚ Qbar := by
  let S := (choices n x).support
  letI : Finite S := (choices n x).support_finite
  exact FiniteGaloisIntermediateField.adjoin ℚ S

theorem support_subset_field (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) :
    (choices n x).support ⊆ ((field n x).toIntermediateField : Set Qbar) := by
  let _ : Finite (choices n x).support := (choices n x).support_finite
  exact FiniteGaloisIntermediateField.subset_adjoin ℚ (choices n x).support

theorem field_le_iff (n : Fin 5 → ℕ) (x : Fin 5 → ℤ)
    (K : FiniteGaloisIntermediateField ℚ Qbar) :
    field n x ≤ K ↔ (choices n x).support ⊆ (K.toIntermediateField : Set Qbar) := by
  let _ : Finite (choices n x).support := (choices n x).support_finite
  let _ : IsGalois ℚ K.toIntermediateField := K.isGalois
  rw [FiniteGaloisIntermediateField.le_iff]
  change (FiniteGaloisIntermediateField.adjoin ℚ
    (choices n x).support).toIntermediateField ≤ K.toIntermediateField ↔ _
  exact (IntermediateField.normalClosure_le_iff_of_normal
    (K₁ := IntermediateField.adjoin ℚ (choices n x).support)
    (K₂ := K.toIntermediateField)).trans IntermediateField.adjoin_le_iff

/-- Restriction to the actual field only uses the already-checked
finite radical identities, not closure of the finite extension
under arbitrary root-taking. -/
def lifts (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) : Lifts (field n x) n x :=
  ((choices n x).restrict (field n x).toIntermediateField.toSubfield
    (support_subset_field n x)).toLifts

end
end CanonicalRadicalField
end StrongRudin.Archimedean

#print axioms StrongRudin.Archimedean.CanonicalRadicalField.lifts
#print axioms StrongRudin.Archimedean.CanonicalRadicalField.field_le_iff
