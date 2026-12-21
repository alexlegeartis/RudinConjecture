import StrongRudin.DyadicSelectedResidueLift
import StrongRudin.DyadicUnramifiedValueGroup
import Mathlib.RingTheory.Valuation.Integral

namespace StrongRudin.Numeric
open Polynomial IsLocalRing WithZero
open scoped IntermediateField
noncomputable section

/-- An explicit full-residue unramified intermediate: its degree is the
residue degree and its value group equals the base value group as subsets
of the selected extension's values. No unramified extension is postulated. -/
theorem selectedResidue_unramified
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : Valuation K ℤᵐ⁰) (W : Valuation L ℤᵐ⁰)
    (e : ℕ) (he : e ≠ 0) (hv : ∀ x, W (algebraMap K L x)=V x^e)
    (H : SelectedResidueConclusion V W (algebraMap K L) e he hv) :
    let A := V.valuationSubring
    let B := W.valuationSubring
    let i := integerLocalMap V W (algebraMap K L) e hv
    let _ : Algebra A B := i.toAlgebra
    let _ : IsLocalHom (algebraMap A B) := integerLocalMap_isLocal V W (algebraMap K L) e he hv
    ∃ (P : A[X]) (b : B), P.Monic ∧ aeval b P = 0 ∧ IsUnit (aeval b P.derivative) ∧
      P.map (residue A) = minpoly (ResidueField A) (residue B b) ∧
      (ResidueField A)⟮residue B b⟯ = ⊤ ∧
      Module.finrank K K⟮(b:L)⟯ = Module.finrank (ResidueField A) (ResidueField B) ∧
      (∀ y : K⟮(b:L)⟯, ∃ c : K, W (y:L) = W (algebraMap K L c)) ∧
      (∀ y : K⟮(b:L)⟯, W (y:L) ≤ 1 → ∃ Q : A[X], (aeval b Q : B) = (y:L)) := by
  let A := V.valuationSubring
  let B := W.valuationSubring
  let i := integerLocalMap V W (algebraMap K L) e hv
  let : Algebra A B := i.toAlgebra
  let : IsLocalHom (algebraMap A B) := integerLocalMap_isLocal V W (algebraMap K L) e he hv
  obtain ⟨P,b,mon,mp,gen,root,unit⟩ := H
  let : IsIntegrallyClosed A := (Valuation.valuationSubring.integers V).isIntegrallyClosed
  let : Algebra A L := ((algebraMap K L).comp (algebraMap A K)).toAlgebra
  let : IsScalarTower A K L := IsScalarTower.of_algebraMap_eq fun a => rfl
  let : IsScalarTower A B L := IsScalarTower.of_algebraMap_eq fun a => rfl
  have m := residue_lift_minpoly (K:=K) (L:=L) P b mon mp root
  change minpoly K (b:L) = P.map (algebraMap A K) at m
  have degreeEq : (minpoly K (b:L)).natDegree =
      (minpoly (ResidueField A) (residue B b)).natDegree := by
    rw [m,mon.natDegree_map,← mp,mon.natDegree_map]
  have inte : IsIntegral K (b:L) := by
    apply minpoly.ne_zero_iff.mp
    rw [m]
    exact (mon.map (algebraMap A K)).ne_zero
  have restrictInt (a : K) (h : W (algebraMap K L a) ≤ 1) : V a ≤ 1 := by
    rw [hv] at h
    by_contra! H
    exact h.not_gt (one_lt_pow₀ H he)
  exact ⟨P,b,mon,root,unit,mp,gen,residue_lift_degree_eq (K:=K) (L:=L) P b mon mp gen root,
    residue_lift_has_base_value_group V W (fun _ => rfl) b inte degreeEq,
    residue_lift_integers_generated V W (fun _ => rfl) b inte degreeEq restrictInt⟩

#print axioms StrongRudin.Numeric.selectedResidue_unramified

end
end StrongRudin.Numeric
