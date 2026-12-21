import StrongRudin.DyadicResidueLift
import Mathlib.RingTheory.Polynomial.GaussLemma
import Mathlib.Algebra.Polynomial.Eval.Irreducible

namespace StrongRudin.Numeric
open Polynomial IsLocalRing
open scoped IntermediateField
noncomputable section

/-- A primitive nonzero residue polynomial of the correct lower degree cannot
vanish at the lift. Thus a normalized polynomial expression of degree below
the residue degree has unit value, rather than accidental cancellation. -/
theorem residue_power_expression_isUnit
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)]
    (b : B) (Q : A[X])
    (hdeg : Q.natDegree < (minpoly (ResidueField A) (residue B b)).natDegree)
    (hQ : Q.map (residue A) ≠ 0) :
    IsUnit (aeval b Q) := by
  apply (residue_ne_zero_iff_isUnit _).mp
  rw [map_aeval_eq_aeval_map (ψ:=residue B) (φ:=residue A) rfl Q b]
  intro he
  have hd := minpoly.dvd (ResidueField A) (residue B b) he
  exact (not_le_of_gt hdeg) ((natDegree_le_of_dvd hd hQ).trans natDegree_map_le)

variable {A B K L : Type*} [CommRing A] [CommRing B] [IsDomain A]
  [IsLocalRing A] [IsLocalRing B] [Algebra A B] [IsLocalHom (algebraMap A B)]
  [Field K] [Field L] [Algebra A K] [IsFractionRing A K] [IsIntegrallyClosed A]
  [Algebra K L] [Algebra B L] [Algebra A L] [IsScalarTower A K L] [IsScalarTower A B L]

/-- The monic Hensel lift is still the minimal polynomial over the actual
fraction field: reduction is irreducible and the lifted polynomial is monic. -/
theorem residue_lift_minpoly
    (P : A[X]) (b : B) (hm : P.Monic)
    (hP : P.map (residue A) = minpoly (ResidueField A) (residue B b))
    (hr : aeval b P = 0) :
    minpoly K (algebraMap B L b) = P.map (algebraMap A K) := by
  have hInt : IsIntegral (ResidueField A) (residue B b) := by
    apply minpoly.ne_zero_iff.mp
    rw [← hP]
    exact (hm.map _).ne_zero
  have hi : Irreducible (P.map (residue A)) := by
    rw [hP]
    exact minpoly.irreducible hInt
  have hi' := Monic.irreducible_of_irreducible_map (residue A) P hm hi
  have hK : Irreducible (P.map (algebraMap A K)) :=
    (Monic.irreducible_iff_irreducible_map_fraction_map (K:=K) hm).mp hi'
  symm
  refine minpoly.eq_of_irreducible_of_monic (x:=algebraMap B L b) hK ?_ (hm.map _)
  have hcomm : (algebraMap B L).comp (algebraMap A B) =
       (algebraMap K L).comp (algebraMap A K) := by
    ext x
    simp only [RingHom.comp_apply,← IsScalarTower.algebraMap_apply A B L,
      ← IsScalarTower.algebraMap_apply A K L]
  have H := map_aeval_eq_aeval_map (ψ:=algebraMap B L) (φ:=algebraMap A K) hcomm.symm P b
  rw [hr,map_zero] at H
  exact H.symm

/-- Exact dimension of the lifted residue subfield, with no assumption on the
degree of the ambient common field or global completion-degree theorem. -/
theorem residue_lift_degree_eq
    (P : A[X]) (b : B) (hm : P.Monic)
    (hP : P.map (residue A) = minpoly (ResidueField A) (residue B b))
    (hgen : (ResidueField A)⟮residue B b⟯ = ⊤)
    (hr : aeval b P = 0) :
    Module.finrank K K⟮algebraMap B L b⟯ = Module.finrank (ResidueField A) (ResidueField B) := by
  have hmin := residue_lift_minpoly (K:=K) (L:=L) P b hm hP hr
  have hnorm : IsIntegral K (algebraMap B L b) := by
    apply minpoly.ne_zero_iff.mp
    rw [hmin]
    exact (hm.map _).ne_zero
  have hInt : IsIntegral (ResidueField A) (residue B b) := by
    apply minpoly.ne_zero_iff.mp
    rw [← hP]
    exact (hm.map _).ne_zero
  rw [IntermediateField.adjoin.finrank hnorm,hmin,hm.natDegree_map,
    ← hm.natDegree_map (residue A),hP,
    ← IntermediateField.adjoin.finrank hInt,
    hgen,IntermediateField.finrank_top']

#print axioms StrongRudin.Numeric.residue_power_expression_isUnit
#print axioms StrongRudin.Numeric.residue_lift_minpoly
#print axioms StrongRudin.Numeric.residue_lift_degree_eq

end
end StrongRudin.Numeric
