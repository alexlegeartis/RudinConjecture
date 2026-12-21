import StrongRudin.CanonicalRadicalNumberField
import StrongRudin.DyadicBaseField

namespace StrongRudin.Archimedean
noncomputable section

namespace Lifts

variable {K E : Type*} [Field K] [Field E] {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
variable (D : Lifts K n x) (f : K →+* E)

private def transportBranch (g : K → K) (t : E) : E := by
  classical
  exact if h : t ∈ Set.range f then f (g h.choose) else 0

private theorem transportBranch_apply_map (g : K → K) (t : K) :
    transportBranch f g (f t) = f (g t) := by
  classical
  have h : f t ∈ Set.range f := Set.mem_range_self t
  unfold transportBranch
  rw [dif_pos h]
  exact congrArg (fun z => f (g z)) (f.injective h.choose_spec)

private theorem fourthChoice_push (j s : K) (k : Fin 4) :
    f (fourthChoice j s k) = fourthChoice (f j) (f s) k := by
  unfold fourthChoice
  split_ifs <;> simp

private theorem fieldPair_push (z : Label → Fin 4 → K) (u : InitialChoice) :
    (f (fieldPair x z u).1, f (fieldPair x z u).2) =
      fieldPair x (fun a k => f (z a k)) u := by
  simp [fieldPair, apply_ite f]

private theorem stepPair_push (r s : K) :
    (f (stepPair r s).1, f (stepPair r s).2) = stepPair (f r) (f s) := by
  simp [stepPair,map_ofNat]

private theorem map_j_sq : (f D.j)^2 = -1 := by
  rw [← map_pow,D.j_sq,map_neg,map_one]

private theorem map_s_pow (u : InitialChoice) :
    (f (D.s u))^4 = (fieldPair x (fun a k => f (D.z a k)) u).2 := by
  rw [← map_pow,D.s_pow]
  exact congrArg Prod.snd (fieldPair_push (x:=x) f D.z u)

private theorem old_admissible (u : InitialChoice) {t : E}
    (h : t^4 = (fieldPair x (fun a k => f (D.z a k)) u).2) :
    ∃ a : K, f a = t ∧ a^4 = (fieldPair x D.z u).2 := by
  obtain ⟨k,hk⟩ := fourthChoice_cover (map_j_sq D f) (h.trans (map_s_pow D f u).symm)
  refine ⟨fourthChoice D.j (D.s u) k, ?_, (fourthChoice_pow D.j_sq _ _).trans (D.s_pow u)⟩
  exact (fourthChoice_push f _ _ _).trans hk

/-- Extend existing Lifts along a field inclusion. Every admissible
second-stage argument already comes from the four old phases; at each
old input the values r' and s' are kept exactly. -/
def mapAlong : Lifts E n x where
  j := f D.j
  j_sq := map_j_sq D f
  z := fun a k => f (D.z a k)
  z_sq := by
    intro a k
    rw [← map_pow,D.z_sq,map_sub,map_natCast,map_natCast]
  r := fun u => f (D.r u)
  s := fun u => f (D.s u)
  r_pow := by
    intro u
    rw [← map_pow,D.r_pow]
    exact congrArg Prod.fst (fieldPair_push (x:=x) f D.z u)
  s_pow := map_s_pow D f
  r' := fun u => transportBranch f (D.r' u)
  s' := fun u => transportBranch f (D.s' u)
  r'_pow := by
    intro u t ht
    obtain ⟨a,ha,haPow⟩ := old_admissible D f u ht
    rw [← ha,transportBranch_apply_map,← map_pow,D.r'_pow u a haPow]
    exact congrArg Prod.fst (stepPair_push f _ _)
  s'_pow := by
    intro u t ht
    obtain ⟨a,ha,haPow⟩ := old_admissible D f u ht
    rw [← ha,transportBranch_apply_map,← map_pow,D.s'_pow u a haPow]
    exact congrArg Prod.snd (stepPair_push f _ _)

theorem mapAlong_r'_apply (u : InitialChoice) (a : K) :
    (D.mapAlong f).r' u (f a) = f (D.r' u a) :=
  transportBranch_apply_map f _ _

theorem mapAlong_s'_apply (u : InitialChoice) (a : K) :
    (D.mapAlong f).s' u (f a) = f (D.s' u a) :=
  transportBranch_apply_map f _ _

end Lifts

namespace CanonicalRadicalField.JointDyadic
open scoped IntermediateField

local instance closureAlgebra : Algebra ℚ Qbar :=
  @AlgebraicClosure.instAlgebra ℚ inferInstance ℚ inferInstance (Algebra.id ℚ)

local instance closureGalois : IsGalois ℚ Qbar :=
  { to_normal := IsAlgClosure.normal ℚ Qbar
    to_isSeparable := IsAlgClosure.separable ℚ Qbar }

variable (n : Fin 5 → ℕ) (x : Fin 5 → ℤ)

private def zetaQbar : Qbar :=
  (IsAlgClosed.exists_pow_nat_eq (choices n x).j (by decide : 0 < (2:ℕ))).choose

private theorem zetaQbar_sq : (zetaQbar n x)^2 = (choices n x).j :=
  (IsAlgClosed.exists_pow_nat_eq (choices n x).j (by decide : 0 < (2:ℕ))).choose_spec

private def sqrtFiveQbar : Qbar :=
  (IsAlgClosed.exists_pow_nat_eq (5:Qbar) (by decide : 0 < (2:ℕ))).choose

private theorem sqrtFiveQbar_sq : sqrtFiveQbar^2 = (5:Qbar) :=
  (IsAlgClosed.exists_pow_nat_eq (5:Qbar) (by decide : 0 < (2:ℕ))).choose_spec

private def alphaQbar : Qbar := (1+sqrtFiveQbar)/2

private theorem alphaQbar_poly : alphaQbar^2-alphaQbar-1 = 0 := by
  have h : alphaQbar^2-alphaQbar-1 = (sqrtFiveQbar^2-5)/4 := by
    unfold alphaQbar
    ring
  rw [h,sqrtFiveQbar_sq,sub_self,zero_div]

private def dyadicGenerators : Set Qbar := {zetaQbar n x, alphaQbar}

private theorem dyadicGenerators_finite : (dyadicGenerators n x).Finite :=
  (Set.finite_singleton _).insert _

/-- No enlargement of a chosen place is necessary: both radical lists
lie in this one finite Galois field before places or weights are chosen. -/
def dyadicEnvelope : FiniteGaloisIntermediateField ℚ Qbar := by
  let : Finite (dyadicGenerators n x) := dyadicGenerators_finite n x
  exact FiniteGaloisIntermediateField.adjoin ℚ (dyadicGenerators n x)

def jointField : FiniteGaloisIntermediateField ℚ Qbar :=
  CanonicalRadicalField.field n x ⊔ dyadicEnvelope n x

instance jointNumberField : NumberField (jointField n x) where
  to_charZero := inferInstance
  to_finiteDimensional := inferInstance

def radicalInclusion : CanonicalRadicalField.field n x →ₐ[ℚ] jointField n x :=
  IntermediateField.inclusion
    (FiniteGaloisIntermediateField.le_iff _ _ |>.mp le_sup_left)

def jointLifts : Lifts (jointField n x) n x :=
  (CanonicalRadicalField.lifts n x).mapAlong (radicalInclusion n x).toRingHom

private theorem dyadicGenerators_in_joint :
    dyadicGenerators n x ⊆ ((jointField n x).toIntermediateField : Set Qbar) := by
  let : Finite (dyadicGenerators n x) := dyadicGenerators_finite n x
  exact (FiniteGaloisIntermediateField.subset_adjoin ℚ (dyadicGenerators n x)).trans
    ((FiniteGaloisIntermediateField.le_iff _ _).mp (le_sup_right :
      dyadicEnvelope n x ≤ jointField n x))

def zeta : jointField n x :=
  ⟨zetaQbar n x, dyadicGenerators_in_joint n x (by simp [dyadicGenerators])⟩

def alpha : jointField n x :=
  ⟨alphaQbar, dyadicGenerators_in_joint n x (by simp [dyadicGenerators])⟩

theorem zeta_sq_jointLifts : (zeta n x)^2 = (jointLifts n x).j := by
  apply Subtype.ext
  exact zetaQbar_sq n x

theorem zeta_fourth : (zeta n x)^4 = -1 := by
  rw [show (4:ℕ)=2*2 by decide,pow_mul,zeta_sq_jointLifts]
  exact (jointLifts n x).j_sq

theorem alpha_poly : (alpha n x)^2-alpha n x-1 = 0 := by
  apply Subtype.ext
  exact alphaQbar_poly

/-- The original degree-small dyadic base sits in the common field
through its usual intermediate-field inclusion. -/
abbrev dyadicBase := StrongRudin.Numeric.dyadicBaseField (zeta n x) (alpha n x)

instance dyadicBaseNumberField : NumberField (dyadicBase n x) :=
  StrongRudin.Numeric.dyadicBase_numberField _ _ (zeta_fourth n x) (alpha_poly n x)

theorem jointLifts_r'_apply (u : InitialChoice) (a : CanonicalRadicalField.field n x) :
    (jointLifts n x).r' u (radicalInclusion n x a) =
      radicalInclusion n x ((CanonicalRadicalField.lifts n x).r' u a) :=
  Lifts.mapAlong_r'_apply _ _ _ _

theorem jointLifts_s'_apply (u : InitialChoice) (a : CanonicalRadicalField.field n x) :
    (jointLifts n x).s' u (radicalInclusion n x a) =
      radicalInclusion n x ((CanonicalRadicalField.lifts n x).s' u a) :=
  Lifts.mapAlong_s'_apply _ _ _ _

end CanonicalRadicalField.JointDyadic
end
end StrongRudin.Archimedean

#print axioms StrongRudin.Archimedean.Lifts.mapAlong
#print axioms StrongRudin.Archimedean.CanonicalRadicalField.JointDyadic.jointNumberField
#print axioms StrongRudin.Archimedean.CanonicalRadicalField.JointDyadic.jointLifts
#print axioms StrongRudin.Archimedean.CanonicalRadicalField.JointDyadic.zeta_sq_jointLifts
#print axioms StrongRudin.Archimedean.CanonicalRadicalField.JointDyadic.dyadicBaseNumberField
#print axioms StrongRudin.Archimedean.CanonicalRadicalField.JointDyadic.jointLifts_r'_apply
#print axioms StrongRudin.Archimedean.CanonicalRadicalField.JointDyadic.jointLifts_s'_apply
