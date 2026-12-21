import StrongRudin.DyadicScalarLocalJet

namespace StrongRudin.Numeric.Concrete
open StrongRudin.FixedPivot IsDedekindDomain FontaineSource
open scoped NumberField IntermediateField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable (u : HeightOneSpectrum (𝓞 K)) (v : NumberField.FinitePlace F)
  [u.asIdeal.LiesOver dyadicPrime] [v.maximalIdeal.asIdeal.LiesOver u.asIdeal]

local instance selectedTransportPrime (v : NumberField.FinitePlace F) :
    Fact (ActualCompletion.prime v).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

local instance selectedTransportNonunit (v : NumberField.FinitePlace F) :
    Fact (¬ IsUnit (ActualCompletion.prime v : 𝓞_ℂ_[ActualCompletion.prime v])) :=
  ⟨cpInt_prime_nonunit (ActualCompletion.prime v)⟩

attribute [local instance] baseAlgebra
local notation "A" => ActualCompletion.pQ v
local notation "L₀" => Bottom u
local notation "L" => Ambient v.maximalIdeal
local notation "T[" t₁ "," t₂ "]" => Selected (v:=u) t₁ t₂

/-- The Qp algebra on the literal selected two-ratio field, through
the already calibrated scalar inclusion of its bottom field. -/
@[instance_reducible]
def dyadicSelectedScalarAlgebra (hp : ActualCompletion.prime v = 2) (t₁ t₂ : L) :
    Algebra A T[t₁,t₂] :=
  ((algebraMap L₀ T[t₁,t₂]).comp (dyadicBottomScalars u v hp)).toAlgebra

/-- The bottom-to-selected map is literally the original algebra map. -/
def dyadicBottomIntoSelected (hp : ActualCompletion.prime v = 2) (t₁ t₂ : L) :
    letI : Algebra A L₀ := dyadicBottomScalarAlgebra u v hp
    letI : Algebra A T[t₁,t₂] := dyadicSelectedScalarAlgebra u v hp t₁ t₂
    L₀ →ₐ[A] T[t₁,t₂] := by
  letI : Algebra A L₀ := dyadicBottomScalarAlgebra u v hp
  letI : Algebra A T[t₁,t₂] := dyadicSelectedScalarAlgebra u v hp t₁ t₂
  exact { algebraMap L₀ T[t₁,t₂] with commutes' := fun _ => rfl }

theorem dyadicBottomIntoSelected_apply (hp : ActualCompletion.prime v = 2) (t₁ t₂ : L) (a : L₀) :
    letI : Algebra A L₀ := dyadicBottomScalarAlgebra u v hp
    letI : Algebra A T[t₁,t₂] := dyadicSelectedScalarAlgebra u v hp t₁ t₂
    dyadicBottomIntoSelected u v hp t₁ t₂ a = algebraMap L₀ T[t₁,t₂] a := rfl

/-- Inclusion of the selected field into the actual ambient completion
commutes with precisely the Qp scalars used by the ambient jet. -/
def dyadicSelectedIntoAmbient (hp : ActualCompletion.prime v = 2) (t₁ t₂ : L) :
    letI : Algebra A T[t₁,t₂] := dyadicSelectedScalarAlgebra u v hp t₁ t₂
    T[t₁,t₂] →ₐ[A] L := by
  letI : Algebra A T[t₁,t₂] := dyadicSelectedScalarAlgebra u v hp t₁ t₂
  exact { algebraMap T[t₁,t₂] L with
    commutes' := fun a => DFunLike.congr_fun (completedMap_comp_dyadicBottomScalars u v hp) a }

theorem dyadicSelectedIntoAmbient_apply (hp : ActualCompletion.prime v = 2) (t₁ t₂ : L)
    (a : T[t₁,t₂]) :
    letI : Algebra A T[t₁,t₂] := dyadicSelectedScalarAlgebra u v hp t₁ t₂
    dyadicSelectedIntoAmbient u v hp t₁ t₂ a = algebraMap T[t₁,t₂] L a := rfl

theorem dyadicSelectedIntoAmbient_comp_bottom (hp : ActualCompletion.prime v = 2) (t₁ t₂ : L) :
    letI : Algebra A L₀ := dyadicBottomScalarAlgebra u v hp
    letI : Algebra A T[t₁,t₂] := dyadicSelectedScalarAlgebra u v hp t₁ t₂
    (dyadicSelectedIntoAmbient u v hp t₁ t₂).comp (dyadicBottomIntoSelected u v hp t₁ t₂) =
      dyadicBottomIntoAmbient u v hp := by
  let : Algebra A L₀ := dyadicBottomScalarAlgebra u v hp
  let : Algebra A T[t₁,t₂] := dyadicSelectedScalarAlgebra u v hp t₁ t₂
  exact AlgHom.ext fun _ => rfl

/-- Restrict one ambient local jet; no chartwise choice of a lift. -/
def dyadicSelectedJet (hp : ActualCompletion.prime v = 2) (t₁ t₂ : L) (J : LocalJet v L) :
    letI : Algebra A T[t₁,t₂] := dyadicSelectedScalarAlgebra u v hp t₁ t₂
    LocalJet v T[t₁,t₂] := by
  letI : Algebra A T[t₁,t₂] := dyadicSelectedScalarAlgebra u v hp t₁ t₂
  exact J.restrict (dyadicSelectedIntoAmbient u v hp t₁ t₂)

theorem dyadicSelectedJet_first_iff_ambient (hp : ActualCompletion.prime v = 2)
    (t₁ t₂ : L) (J : LocalJet v L) (a : T[t₁,t₂]) (δ : ActualCompletion.pC v) :
    letI : Algebra A T[t₁,t₂] := dyadicSelectedScalarAlgebra u v hp t₁ t₂
    (dyadicSelectedJet u v hp t₁ t₂ J).IsFirst a δ ↔
      J.IsFirst (algebraMap T[t₁,t₂] L a) δ := Iff.rfl

theorem dyadicSelectedJet_first_iff_bottom (hp : ActualCompletion.prime v = 2)
    (t₁ t₂ : L) (J : LocalJet v L) (a : L₀) (δ : ActualCompletion.pC v) :
    letI : Algebra A L₀ := dyadicBottomScalarAlgebra u v hp
    letI : Algebra A T[t₁,t₂] := dyadicSelectedScalarAlgebra u v hp t₁ t₂
    ((dyadicSelectedJet u v hp t₁ t₂ J).restrict
      (dyadicBottomIntoSelected u v hp t₁ t₂)).IsFirst a δ ↔
      (dyadicBottomJet u v hp J).IsFirst a δ := Iff.rfl

/-- Canonical jet on the selected field, restricted from the same
chosen ambient completion embedding. -/
def canonicalDyadicSelectedJet (hp : ActualCompletion.prime v = 2) (t₁ t₂ : L) :
    letI : Algebra A T[t₁,t₂] := dyadicSelectedScalarAlgebra u v hp t₁ t₂
    LocalJet v T[t₁,t₂] :=
  dyadicSelectedJet u v hp t₁ t₂ (localJetOfFinite (v:=v) (ActualCompletion.completionToCp v))

theorem canonicalDyadicSelectedJet_emb_apply (hp : ActualCompletion.prime v = 2)
    (t₁ t₂ : L) (a : T[t₁,t₂]) :
    letI : Algebra A T[t₁,t₂] := dyadicSelectedScalarAlgebra u v hp t₁ t₂
    (canonicalDyadicSelectedJet u v hp t₁ t₂).emb a = selectedToCp u v t₁ t₂ a := rfl

/-- If the actual selected chart represents a global element, its first
coefficients are exactly the ones in the canonical global slot, not
merely coefficients with comparable size. -/
theorem canonicalDyadicSelectedJet_first_iff_global (hp : ActualCompletion.prime v = 2)
    (t₁ t₂ : L) (a : T[t₁,t₂]) (x : F)
    (same : algebraMap T[t₁,t₂] L a = algebraMap F L x) (δ : ActualCompletion.pC v) :
    letI : Algebra A T[t₁,t₂] := dyadicSelectedScalarAlgebra u v hp t₁ t₂
    (canonicalDyadicSelectedJet u v hp t₁ t₂).IsFirst a δ ↔
      (actualBaseSlot v).IsFirst x δ := by
  let : Algebra A T[t₁,t₂] := dyadicSelectedScalarAlgebra u v hp t₁ t₂
  let J := localJetOfFinite (v:=v) (ActualCompletion.completionToCp v)
  have h : J.emb.toRingHom.comp (algebraMap F L) = ActualCompletion.inducingEmbedding v :=
    RingHom.ext (ActualCompletion.completionToCp_algebraMap v)
  change (dyadicSelectedJet u v hp t₁ t₂ J).IsFirst a δ ↔ _
  rw [dyadicSelectedJet_first_iff_ambient, same]
  exact J.first_iff_global (algebraMap F L) h x δ

end
end StrongRudin.Numeric.Concrete

#print axioms StrongRudin.Numeric.Concrete.dyadicSelectedIntoAmbient_comp_bottom
#print axioms StrongRudin.Numeric.Concrete.dyadicSelectedJet_first_iff_bottom
#print axioms StrongRudin.Numeric.Concrete.canonicalDyadicSelectedJet_emb_apply
#print axioms StrongRudin.Numeric.Concrete.canonicalDyadicSelectedJet_first_iff_global
