import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.NumberTheory.NumberField.Basic

namespace StrongRudin
open Polynomial
open scoped IntermediateField
noncomputable section

variable {A K : Type*} [CommRing A] [Field K]
variable (q : A →+* K) (onto : Function.Surjective q)
variable (squareZero : ∀ {a b : A}, q a = 0 → q b = 0 → a*b=0)
include onto squareZero

theorem isUnit_of_nonzero_of_squareZero {a : A} (ha : q a ≠ 0) : IsUnit a := by
  obtain ⟨b,hb⟩ := onto (q a)⁻¹
  let z := 1-a*b
  have Z : q z = 0 := by simp [z,hb,ha]
  have E : z*z=0 := squareZero Z Z
  have H : a*(b*(1+z)) = 1 := by
    calc
      a*(b*(1+z)) = (1-z)*(1+z) := by unfold z; ring
      _ = 1-z*z := by ring
      _ = 1 := by rw [E,sub_zero]
  exact ⟨⟨a,b*(1+z),H,(mul_comm _ _).trans H⟩,rfl⟩

def rationalLift [CharZero K] : ℚ →+* A :=
  IsLocalization.lift (M := nonZeroDivisors ℤ) (S := ℚ) (g := Int.castRingHom A)
    (fun z => isUnit_of_nonzero_of_squareZero q onto @squareZero (by
      change q (z.val : A) ≠ 0
      rw [map_intCast,Int.cast_ne_zero]
      exact mem_nonZeroDivisors_iff_ne_zero.mp z.property))

/-- One Newton correction lifts a simple algebraic root across a
square-zero kernel; this is exact, not a limiting construction. -/
theorem liftSimpleRoot {L : Type*} [CommRing L] (g : L →+* A) (P : L[X]) (x : K)
    (hx : P.eval₂ (q.comp g) x = 0) (hd : P.derivative.eval₂ (q.comp g) x ≠ 0) :
    ∃ y : A, q y=x ∧ P.eval₂ g y=0 := by
  obtain ⟨a,ha⟩ := onto x
  let v := P.eval₂ g a
  let d := P.derivative.eval₂ g a
  have hv : q v = 0 := by rw [show v=P.eval₂ g a by rfl,hom_eval₂,ha,hx]
  have hD : q d ≠ 0 := by rw [show d=P.derivative.eval₂ g a by rfl,hom_eval₂,ha]; exact hd
  have u : IsUnit d := isUnit_of_nonzero_of_squareZero q onto @squareZero hD
  let U : Aˣ := u.unit
  let ε : A := -v * (↑(U⁻¹) : A)
  have he : q ε = 0 := by simp [ε,hv]
  have hs : ε^2=0 := by rw [pow_two]; exact squareZero he he
  have I : (↑(U⁻¹) : A)*d=1 := by
    have hU : (U:A) = d := u.unit_spec
    rw [← hU]; exact Units.inv_mul _
  refine ⟨a+ε,by rw [map_add,ha,he,add_zero],?_⟩
  rw [eval₂_eq_eval_map,eval_add_of_sq_eq_zero _ _ _ hs,derivative_map,← eval₂_eq_eval_map,
    ← eval₂_eq_eval_map]
  change v + d*ε = 0
  rw [mul_comm d ε]
  rw [show ε*d = -v*((↑(U⁻¹):A)*d) by unfold ε; ring, I]
  ring

/-- Extend the given compatible base-field lift across a finite separable
extension through an actual square-zero quotient. -/
theorem exists_finiteSeparable_lift {L F : Type*} [Field L] [Field F] [Algebra L F]
    [FiniteDimensional L F] [Algebra.IsSeparable L F]
    (f : F →+* K) (g : L →+* A) (W : q.comp g = f.comp (algebraMap L F)) :
    ∃ H : F →+* A, q.comp H=f ∧ H.comp (algebraMap L F)=g := by
  obtain ⟨α,hα⟩ := Field.exists_primitive_element L F
  let P := minpoly L α
  have hz : P.eval₂ (q.comp g) (f α) = 0 := by
    rw [W,← hom_eval₂,← aeval_def,minpoly.aeval,map_zero]
  have hd : P.derivative.eval₂ (q.comp g) (f α) ≠ 0 := by
    rw [W,← hom_eval₂,← aeval_def, map_ne_zero_iff _ f.injective]
    exact (Algebra.IsSeparable.isSeparable L α).aeval_derivative_ne_zero (minpoly.aeval L α)
  obtain ⟨y,hy,hr⟩ := liftSimpleRoot q onto @squareZero g P (f α) hz hd
  let E : AdjoinRoot P ≃ₐ[L] F :=
    ((IntermediateField.adjoinRootEquivAdjoin L (Algebra.IsSeparable.isIntegral L α)).trans
      (IntermediateField.equivOfEq hα)).trans IntermediateField.topEquiv
  have Er : E (AdjoinRoot.root P) = α := by
    simp [E,P,IntermediateField.adjoinRootEquivAdjoin_apply_root]
  let H : AdjoinRoot P →+* A := AdjoinRoot.lift g y hr
  refine ⟨H.comp E.symm.toRingHom,?_,?_⟩
  · apply RingHom.ext
    intro z
    obtain ⟨s,rfl⟩ := E.surjective z
    change q (H (E.symm (E s))) = f (E s)
    rw [E.symm_apply_apply]
    induction s using AdjoinRoot.induction_on with
    | ih Q =>
      have H1 : H (AdjoinRoot.mk P Q) = Q.eval₂ g y := AdjoinRoot.lift_mk hr _
      have H2 : E (AdjoinRoot.mk P Q) = Q.eval₂ (algebraMap L F) α := by
        rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply,Er,aeval_def]
      rw [H1,H2,hom_eval₂,hom_eval₂,hy,W]
  · apply RingHom.ext
    intro l
    have Eℓ : E.symm (algebraMap L F l) = AdjoinRoot.of P l := by
      exact E.symm.commutes l
    change H (E.symm (algebraMap L F l)) = g l
    rw [Eℓ,AdjoinRoot.lift_of hr]

/-- The rational base lift is forced, so no auxiliary numerical
or homomorphism input is needed for a number field. -/
theorem exists_numberField_lift [CharZero K] {F : Type*} [Field F] [NumberField F]
    (f : F →+* K) : ∃ H : F →+* A, q.comp H = f := by
  obtain ⟨H,hh,-⟩ := exists_finiteSeparable_lift q onto @squareZero f
    (rationalLift q onto @squareZero) (Subsingleton.elim _ _)
  exact ⟨H,hh⟩

omit onto in
/-- Two lifts that agree on the base field and reduce to the same embedding
agree on a finite separable extension. -/
theorem finiteSeparable_lift_unique {L F : Type*} [Field L] [Field F] [Algebra L F]
    [FiniteDimensional L F] [Algebra.IsSeparable L F]
    (f : F →+* K) (g h : F →+* A) (hg : q.comp g = f) (hh : q.comp h = f)
    (compat : g.comp (algebraMap L F) = h.comp (algebraMap L F)) :
    g=h := by
  obtain ⟨α,hα⟩ := Field.exists_primitive_element L F
  let P := minpoly L α
  let qg := g.comp (algebraMap L F)
  let qh := h.comp (algebraMap L F)
  have C : qg = qh := compat
  have G0 : P.eval₂ qh (g α)=0 := by
    rw [← C]
    change P.eval₂ (g.comp (algebraMap L F)) (g α)=0
    rw [← hom_eval₂,← aeval_def,minpoly.aeval,map_zero]
  have H0 : P.eval₂ qh (h α)=0 := by
    change P.eval₂ (h.comp (algebraMap L F)) (h α)=0
    rw [← hom_eval₂,← aeval_def,minpoly.aeval,map_zero]
  let ε := g α-h α
  have Hqg : q (g α)=f α := DFunLike.congr_fun hg α
  have Hqh : q (h α)=f α := DFunLike.congr_fun hh α
  have hz : q ε=0 := by simp [ε,Hqg,Hqh]
  have hsq : ε^2=0 := by rw [pow_two]; exact squareZero hz hz
  let d := P.derivative.eval₂ qh (h α)
  have D0 : d*ε=0 := by
    have Z := eval_add_of_sq_eq_zero (P.map qh) (h α) ε hsq
    rw [derivative_map,← eval₂_eq_eval_map,← eval₂_eq_eval_map,← eval₂_eq_eval_map,H0,zero_add] at Z
    have A : h α+ε=g α := by unfold ε; ring
    rw [A,G0] at Z
    exact Z.symm
  -- The inverse comes from F, so no surjectivity is needed for uniqueness.
  have E : d = h (aeval α P.derivative) := by
    change P.derivative.eval₂ (h.comp (algebraMap L F)) (h α) = _
    rw [← hom_eval₂,aeval_def]
  have N : aeval α P.derivative ≠ 0 :=
    (Algebra.IsSeparable.isSeparable L α).aeval_derivative_ne_zero (minpoly.aeval L α)
  have U : IsUnit d := by
    rw [E]
    exact (isUnit_iff_ne_zero.mpr N).map h
  have e0 := U.mul_left_cancel (D0.trans (mul_zero d).symm)
  have eqα : g α=h α := sub_eq_zero.mp e0
  let E0 : AdjoinRoot P ≃ₐ[L] F :=
    ((IntermediateField.adjoinRootEquivAdjoin L (Algebra.IsSeparable.isIntegral L α)).trans
      (IntermediateField.equivOfEq hα)).trans IntermediateField.topEquiv
  have Er : E0 (AdjoinRoot.root P) = α := by
    simp [E0,P,IntermediateField.adjoinRootEquivAdjoin_apply_root]
  apply RingHom.ext
  intro z
  obtain ⟨s,rfl⟩ := E0.surjective z
  induction s using AdjoinRoot.induction_on with
  | ih Q =>
    have H2 : E0 (AdjoinRoot.mk P Q) = Q.eval₂ (algebraMap L F) α := by
      rw [← AdjoinRoot.aeval_eq, ← aeval_algHom_apply,Er,aeval_def]
    rw [H2,hom_eval₂,hom_eval₂,eqα]
    change Q.eval₂ qg (h α) = Q.eval₂ qh (h α)
    rw [C]

omit onto in
theorem numberField_lift_unique {F : Type*} [Field F] [NumberField F]
    (f : F →+* K) (g h : F →+* A) (hg : q.comp g=f) (hh : q.comp h=f) :
    g=h :=
  finiteSeparable_lift_unique q @squareZero f g h hg hh
    (Subsingleton.elim (g.comp (algebraMap ℚ F)) (h.comp (algebraMap ℚ F)))

end

#print axioms StrongRudin.exists_finiteSeparable_lift
#print axioms StrongRudin.exists_numberField_lift
#print axioms StrongRudin.finiteSeparable_lift_unique
#print axioms StrongRudin.numberField_lift_unique

end StrongRudin
