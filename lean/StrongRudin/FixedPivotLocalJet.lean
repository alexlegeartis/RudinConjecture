import StrongRudin.FixedPivotPadicScalarLift

namespace StrongRudin.FixedPivot.FontaineSource
open FontaineBridge SpectralPaper
open scoped NumberField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
local notation "P[" v "]" => NumberFieldWeights.p v
local instance jetPrime (v : V F) : Fact P[v].Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local instance jetNonunit (v : V F) : Fact (¬ IsUnit (P[v] : 𝓞_ℂ_[P[v]])) :=
  ⟨cpInt_prime_nonunit P[v]⟩
local notation "C[" v "]" => actualIntegralPresentation v

/-- A compatible local algebraic lift uses the same first-order quotient
and the same lift of the p-adic scalars as the global place. -/
structure LocalJet (v : V F) (E : Type*) [Field E] [Algebra ℚ_[P[v]] E] where
  emb : E →ₐ[ℚ_[P[v]]] CpAt v
  lift : E →+* C[v].H02
  reduces : C[v].thetaH.comp lift = emb.toRingHom
  scalar : lift.comp (algebraMap ℚ_[P[v]] E) = padicScalarLift v

variable {v : V F} {E : Type*} [Field E] [Algebra ℚ_[P[v]] E]

/-- Canonical compatible lift on the chosen finite local extension. -/
def localJetOfFinite [FiniteDimensional ℚ_[P[v]] E]
    (f : E →ₐ[ℚ_[P[v]]] CpAt v) : LocalJet v E := by
  classical
  let cert := exists_padicFieldLift v f.toRingHom f.comp_algebraMap
  exact ⟨f,cert.choose,cert.choose_spec.1,cert.choose_spec.2⟩

variable (J : LocalJet v E)

theorem LocalJet.reduces_apply (t : E) : C[v].thetaH (J.lift t) = J.emb t :=
  DFunLike.congr_fun J.reduces t

/-- Exact first coefficient, with the bracket retained so coefficient
uniqueness does not equate two different root choices. -/
def LocalJet.IsFirst (t : E) (δ : CpAt v) : Prop :=
  ∃ (r : RootSystem v (J.emb t)) (w : C[v].H02),
    C[v].thetaH w=δ ∧
    J.lift t=C[v].toH (C[v].bracket r)+C[v].toH C[v].xi*w

theorem LocalJet.firstFor (t : E) (r : RootSystem v (J.emb t)) :
    ∃ w : C[v].H02, J.lift t=C[v].toH (C[v].bracket r)+C[v].toH C[v].xi*w := by
  let diff := J.lift t-C[v].toH (C[v].bracket r)
  obtain ⟨f,hf⟩ := Ideal.Quotient.mk_surjective (I:=C[v].ideal2) diff
  have K : f ∈ RingHom.ker C[v].thetaInv := by
    rw [RingHom.mem_ker,← C[v].thetaH_mk f,hf]
    change C[v].thetaH (J.lift t-C[v].toH (C[v].bracket r))=0
    rw [map_sub,J.reduces_apply,C[v].thetaH_toH,C[v].bracket_eval,sub_self]
  rw [actualThetaInv_kernel,Ideal.mem_span_singleton] at K
  obtain ⟨a,ae⟩ := K
  let u := Ideal.Quotient.mk C[v].ideal2 a
  refine ⟨u,eq_add_of_sub_eq' ?_⟩
  change diff=C[v].toH C[v].xi*u
  rw [← hf,ae,map_mul]
  rfl

theorem LocalJet.first_exists (t : E) (ht : ‖J.emb t‖≤1) : ∃ δ, J.IsFirst t δ := by
  let r := rootSystem v (J.emb t) ht
  obtain ⟨w,h⟩ := J.firstFor t r
  exact ⟨C[v].thetaH w,r,w,rfl,h⟩

/-- Restricting the local lift to the global number field produces
exactly the chosen global algebraic lift, not a new first coefficient. -/
theorem LocalJet.compatibleGlobal (ι : F →+* E)
    (h : J.emb.toRingHom.comp ι = ActualCompletion.inducingEmbedding v) :
    J.lift.comp ι=(actualBaseSlot v).lift :=
  (actualBaseSlot_lift_unique v _ (by rw [← RingHom.comp_assoc,J.reduces,h])).symm

theorem LocalJet.first_iff_global (ι : F →+* E)
    (h : J.emb.toRingHom.comp ι = ActualCompletion.inducingEmbedding v)
    (t : F) (δ : CpAt v) :
    J.IsFirst (ι t) δ ↔ (actualBaseSlot v).IsFirst t δ := by
  have he : J.emb (ι t)=ActualCompletion.inducingEmbedding v t := DFunLike.congr_fun h t
  have hl : J.lift (ι t)=(actualBaseSlot v).lift t :=
    DFunLike.congr_fun (J.compatibleGlobal ι h) t
  unfold LocalJet.IsFirst AtBaseSlot.IsFirst
  simp only [hl]
  generalize J.emb (ι t)=x at he ⊢
  rw [he]


/-- An integral Fontaine lift has an integral evaluated first
coefficient for every admissible root system. -/
theorem LocalJet.first_integral_of_integral_lift {t : E} {δ : CpAt v}
    (d : J.IsFirst t δ) {a : actualAInf v} (h : J.lift t=C[v].toH a) :
    ‖δ‖≤1 := by
  obtain ⟨r,w,hw,hr⟩ := d
  have E : C[v].theta a=J.emb t := by
    rw [← C[v].thetaH_toH,← h,J.reduces_apply]
  have K : a-C[v].bracket r ∈ RingHom.ker C[v].theta := by
    rw [RingHom.mem_ker,map_sub,E,C[v].bracket_eval,sub_self]
  rw [actualTheta_kernel,Ideal.mem_span_singleton] at K
  obtain ⟨b,hb⟩ := K
  have C : C[v].toH C[v].xi * C[v].toH b = C[v].toH C[v].xi*w := by
    have Z := congrArg C[v].toH hb
    rw [map_sub,map_mul,← h,hr] at Z
    linear_combination -Z
  have T := C[v].thetaH_of_xi_mul_eq (actualXiInv_regular v) C
  rw [C[v].thetaH_toH,hw] at T
  rw [← T]
  exact (actualIntegralLocalLaws v).thetaIntegral b

/-- The scalar lift sends each p-adic integer to the integral Witt
ring, so all its admissible first coefficients are integral. -/
theorem LocalJet.first_padicInt_integral (a : ℤ_[P[v]]) {δ : CpAt v}
    (d : J.IsFirst (algebraMap ℚ_[P[v]] E (algebraMap ℤ_[P[v]] ℚ_[P[v]] a)) δ) :
    ‖δ‖≤1 := by
  apply J.first_integral_of_integral_lift d (a := padicIntAInf v a)
  rw [show J.lift (algebraMap ℚ_[P[v]] E (algebraMap ℤ_[P[v]] ℚ_[P[v]] a)) =
      padicScalarLift v (algebraMap ℤ_[P[v]] ℚ_[P[v]] a) from
    DFunLike.congr_fun J.scalar _]
  rw [padicScalarLift,IsLocalization.lift_eq]
  rfl


/-- The compatible lift is unique once its embedding and its scalar
restriction are fixed. -/
theorem LocalJet.lift_unique [FiniteDimensional ℚ_[P[v]] E]
    (J₁ J₂ : LocalJet v E) (h : J₁.emb=J₂.emb) : J₁.lift=J₂.lift := by
  apply StrongRudin.finiteSeparable_lift_unique (L := ℚ_[P[v]]) _
    (@actualThetaH_squareZero F _ _ v) J₁.emb.toRingHom J₁.lift J₂.lift J₁.reduces
  · rw [J₂.reduces, h]
  · rw [J₁.scalar,J₂.scalar]

/-- Restriction along a local field inclusion keeps the same choice of
Fontaine quotient and p-adic scalar map. -/
def LocalJet.restrict {L : Type*} [Field L] [Algebra ℚ_[P[v]] L]
    (i : L →ₐ[ℚ_[P[v]]] E) : LocalJet v L where
  emb := J.emb.comp i
  lift := J.lift.comp i.toRingHom
  reduces := by rw [← RingHom.comp_assoc,J.reduces]; rfl
  scalar := by
    apply RingHom.ext
    intro x
    change J.lift (i (algebraMap ℚ_[P[v]] L x)) = padicScalarLift v x
    rw [i.commutes]
    exact DFunLike.congr_fun J.scalar x

theorem LocalJet.first_restrict {L : Type*} [Field L] [Algebra ℚ_[P[v]] L]
    (i : L →ₐ[ℚ_[P[v]]] E) (t : L) (δ : CpAt v) :
    (J.restrict i).IsFirst t δ ↔ J.IsFirst (i t) δ := Iff.rfl

end
end StrongRudin.FixedPivot.FontaineSource

#print axioms StrongRudin.FixedPivot.FontaineSource.localJetOfFinite
#print axioms StrongRudin.FixedPivot.FontaineSource.LocalJet.firstFor
#print axioms StrongRudin.FixedPivot.FontaineSource.LocalJet.first_iff_global

#print axioms StrongRudin.FixedPivot.FontaineSource.LocalJet.first_padicInt_integral

#print axioms StrongRudin.FixedPivot.FontaineSource.LocalJet.lift_unique
