import StrongRudin.DyadicUnramifiedLift
import Mathlib.Algebra.Polynomial.RingDivision

namespace StrongRudin.Numeric
open Polynomial IsLocalRing WithZero
open scoped IntermediateField
noncomputable section

/-- The lift of the primitive residue field adds no valuation values. Choose a
  coefficient of largest value, divide by it, and use irreducibility of the
  residue polynomial at degree below the lifted generator's degree. -/
theorem residue_lift_scaled_unit_repr
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    (V : Valuation K ℤᵐ⁰) (W : Valuation L ℤᵐ⁰)
    [Algebra V.valuationSubring W.valuationSubring]
    [IsLocalHom (algebraMap V.valuationSubring W.valuationSubring)]
    (compat : ∀ a : V.valuationSubring,
      (algebraMap V.valuationSubring W.valuationSubring a : L) =
        algebraMap K L (a:K))
    (b : W.valuationSubring) (hint : IsIntegral K (b:L))
    (hdegree : (minpoly K (b:L)).natDegree =
      (minpoly (ResidueField V.valuationSubring) (residue W.valuationSubring b)).natDegree)
    (z : K⟮(b:L)⟯) (hz : (z:L) ≠ 0) :
    ∃ a : K, a ≠ 0 ∧ ∃ P : V.valuationSubring[X],
      IsUnit (aeval b P) ∧ (z:L) = algebraMap K L a * (aeval b P : W.valuationSubring) := by
  classical
  let A := V.valuationSubring
  let B := W.valuationSubring
  have hzA : (z:L) ∈ Algebra.adjoin K {(b:L)} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic]
    exact z.property
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hzA
  obtain ⟨Q,hQ⟩ := hzA
  let M := minpoly K (b:L)
  let f := Q %ₘ M
  have hf : aeval (b:L) f = (z:L) :=
    (aeval_modByMonic_eq_self_of_root (minpoly.aeval K (b:L))).trans hQ
  have hf₀ : f ≠ 0 := by
    intro h
    exact hz (by simpa [h] using hf.symm)
  obtain ⟨i,hi,hm⟩ := Finset.exists_max_image f.support
    (fun i => V (f.coeff i)) (support_nonempty.mpr hf₀)
  let c := f.coeff i
  have hc : c ≠ 0 := mem_support_iff.mp hi
  let g := C c⁻¹ * f
  have hgi : g.coeff i = 1 := by
    change (C c⁻¹ * f).coeff i = 1
    rw [coeff_C_mul,show f.coeff i=c by rfl,inv_mul_cancel₀ hc]
  have hcoeff (j : ℕ) : V (g.coeff j) ≤ 1 := by
    change V ((C c⁻¹ * f).coeff j) ≤ 1
    rw [coeff_C_mul]
    by_cases hj : j ∈ f.support
    · rw [mul_comm,← div_eq_mul_inv,map_div₀,div_le_iff₀
        (zero_lt_iff.mpr ((V.ne_zero_iff).mpr hc)),one_mul]
      exact hm _ hj
    · rw [notMem_support_iff.mp hj,mul_zero,map_zero]
      exact zero_le
  have hl : g ∈ lifts (algebraMap A K) := by
    apply (lifts_iff_coeff_lifts g).mpr
    intro j
    exact ⟨⟨g.coeff j,hcoeff j⟩,rfl⟩
  obtain ⟨P,hP⟩ := (lifts_iff_set_range g).mp hl
  have hpdeg : P.natDegree <
      (minpoly (ResidueField A) (residue B b)).natDegree := by
    have hfg : f.natDegree = g.natDegree := by
      dsimp [g]
      rw [natDegree_C_mul (inv_ne_zero hc)]
    rw [← hdegree,← natDegree_map_eq_of_injective (IsFractionRing.injective A K) P,hP,
      ← hfg]
    exact natDegree_modByMonic_lt Q (minpoly.monic hint) (minpoly.ne_one K (b:L))
  have hP1 : P.coeff i = 1 := by
    apply (IsFractionRing.injective A K)
    rw [← coeff_map,hP,hgi,map_one]
  have hrP : P.map (residue A) ≠ 0 := by
    intro h
    have l := congrArg (fun p => coeff p i) h
    rw [coeff_map,hP1,map_one,coeff_zero] at l
    exact one_ne_zero l
  have hunit : IsUnit (aeval b P) := residue_power_expression_isUnit b P hpdeg hrP
  have hcomm : (algebraMap B L).comp (algebraMap A B) =
       (algebraMap K L).comp (algebraMap A K) := RingHom.ext compat
  have happ := map_aeval_eq_aeval_map (ψ:=algebraMap B L) (φ:=algebraMap A K) hcomm.symm P b
  rw [hP] at happ
  dsimp only [g] at happ
  rw [map_mul,aeval_C,map_inv₀] at happ
  change (aeval b P : L) = (algebraMap K L c)⁻¹ * aeval (b:L) f at happ
  rw [hf] at happ
  refine ⟨c,hc,P,hunit,?_⟩
  rw [happ,← mul_assoc,mul_inv_cancel₀ ((_root_.map_ne_zero _).mpr hc),one_mul]

section

variable {K L : Type*} [Field K] [Field L] [Algebra K L]
variable (V : Valuation K ℤᵐ⁰) (W : Valuation L ℤᵐ⁰)
variable [Algebra V.valuationSubring W.valuationSubring]
    [IsLocalHom (algebraMap V.valuationSubring W.valuationSubring)]
variable (compat : ∀ a : V.valuationSubring,
      (algebraMap V.valuationSubring W.valuationSubring a : L) =
        algebraMap K L (a:K))
variable (b : W.valuationSubring) (hint : IsIntegral K (b:L))
variable (hdegree : (minpoly K (b:L)).natDegree =
      (minpoly (ResidueField V.valuationSubring) (residue W.valuationSubring b)).natDegree)

include V compat hint hdegree in
/-- Every value of the lifted residue subfield already occurs on the base. -/
theorem residue_lift_has_base_value_group (z : K⟮(b:L)⟯) :
    ∃ a : K, W (z:L) = W (algebraMap K L a) := by
  by_cases h : (z:L) = 0
  · exact ⟨0,by simp [h]⟩
  obtain ⟨a,-,P,hu,hz⟩ := residue_lift_scaled_unit_repr V W compat b hint hdegree z h
  have hu' : W ((aeval b P : W.valuationSubring):L) = 1 :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.valuationSubring.integers W)).mp hu
  exact ⟨a,by rw [hz,map_mul,hu',mul_one]⟩

include compat hint hdegree in
/-- The valuation ring of the lifted residue subfield is generated over
the base integers by the unit-derivative Hensel root. This is an integer
normal form, not just a field generation statement. -/
theorem residue_lift_integers_generated
    (intRestrict : ∀ a : K, W (algebraMap K L a) ≤ 1 → V a ≤ 1)
    (z : K⟮(b:L)⟯) (hzi : W (z:L) ≤ 1) :
    ∃ P : V.valuationSubring[X], (aeval b P : W.valuationSubring) = (z:L) := by
  by_cases h : (z:L) = 0
  · exact ⟨0,by simp [h]⟩
  obtain ⟨a,-,Q,hu,hz⟩ := residue_lift_scaled_unit_repr V W compat b hint hdegree z h
  have hu' : W ((aeval b Q : W.valuationSubring):L) = 1 :=
    (Valuation.Integers.isUnit_iff_valuation_eq_one
      (Valuation.valuationSubring.integers W)).mp hu
  have ha : V a ≤ 1 := intRestrict a (by simpa only [hz,map_mul,hu',mul_one] using hzi)
  let a₀ : V.valuationSubring := ⟨a,ha⟩
  refine ⟨C a₀ * Q,?_⟩
  rw [map_mul,aeval_C]
  change (algebraMap V.valuationSubring W.valuationSubring a₀ : L) *
    ((aeval b Q : W.valuationSubring):L) = (z:L)
  rw [compat]
  exact hz.symm

end

#print axioms StrongRudin.Numeric.residue_lift_has_base_value_group
#print axioms StrongRudin.Numeric.residue_lift_integers_generated

end
end StrongRudin.Numeric
