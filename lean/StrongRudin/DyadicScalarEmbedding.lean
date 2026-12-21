import StrongRudin.DyadicCpEmbedding

namespace StrongRudin.Numeric
open StrongRudin.FixedPivot IsDedekindDomain
open scoped NumberField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Reindex the actual p-adic fields along equality of their prime
indices. These maps do not choose a new embedding. -/
def padicPrimeCongr {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p = q) :
    ℚ_[p] ≃+* ℚ_[q] := by
  subst q
  exact RingEquiv.refl _

theorem padicPrimeCongr_continuous {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p = q) :
    Continuous (padicPrimeCongr h) := by
  subst q
  exact continuous_id

def padicIntPrimeCongr {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p = q) :
    ℤ_[p] ≃+* ℤ_[q] := by
  subst q
  exact RingEquiv.refl _

theorem padicPrimeCongr_int {p q : ℕ} [Fact p.Prime] [Fact q.Prime] (h : p = q)
    (c : ℤ_[p]) : padicPrimeCongr h (c:ℚ_[p]) = (padicIntPrimeCongr h c:ℚ_[q]) := by
  subst q
  rfl

theorem padicIntPrimeCongr_comp_symm {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (h : p=q) (c : ℤ_[q]) :
    padicIntPrimeCongr h (padicIntPrimeCongr h.symm c) = c := by
  subst q
  rfl

theorem dyadicPadicEmbedding_continuous {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver dyadicPrime] :
    Continuous (dyadicPadicEmbedding v) := by
  unfold dyadicPadicEmbedding
  exact (HeightOneSpectrum.adicCompletion.continuous_ofCompletion K v).comp
    (UniformSpace.Completion.continuous_map.comp
      ((HeightOneSpectrum.adicCompletion.continuous_toCompletion ℚ _).comp
        (Padic.adicCompletionEquiv ℤ ⟨2,Nat.prime_two⟩).continuous_toFun))

namespace Concrete

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
  [Algebra K F]
variable (v : HeightOneSpectrum (𝓞 K)) (w : NumberField.FinitePlace F)
  [v.asIdeal.LiesOver dyadicPrime] [w.maximalIdeal.asIdeal.LiesOver v.asIdeal]

local instance scalarAtPrime (w : NumberField.FinitePlace F) :
    Fact (ActualCompletion.prime w).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime w⟩

/-- View the actual bottom completion as an algebra over the literal
indexed p-adic scalars at the selected ambient place. -/
def dyadicBottomScalars (hp : ActualCompletion.prime w = 2) :
    ActualCompletion.pQ w →+* Bottom v :=
  (dyadicPadicEmbedding v).comp (padicPrimeCongr hp).toRingHom

/-- The completed inclusion commutes with the actual p-adic scalars.
Both maps are continuous and agree on the dense subfield Q because
they are ring homomorphisms. -/
theorem completedMap_comp_dyadicBottomScalars (hp : ActualCompletion.prime w = 2) :
    (ActualCompletion.completedMap v w.maximalIdeal).comp (dyadicBottomScalars v w hp) =
      ActualCompletion.padicBaseHom w := by
  let f := (ActualCompletion.completedMap (K:=K) (L:=F) v w.maximalIdeal).comp
    (dyadicBottomScalars v w hp)
  let g := ActualCompletion.padicBaseHom w
  have cf : Continuous f := (ActualCompletion.completedMap_continuous
    (K:=K) (L:=F) v w.maximalIdeal).comp
      ((dyadicPadicEmbedding_continuous v).comp (padicPrimeCongr_continuous hp))
  have cg : Continuous g := ActualCompletion.padicBaseHom_continuous w
  have eq : (f : ActualCompletion.pQ w → ActualCompletion.localF w) =
      (g : ActualCompletion.pQ w → ActualCompletion.localF w) :=
    (Padic.denseRange_ratCast (ActualCompletion.prime w)).equalizer cf cg (by
      funext a
      change f (a : ActualCompletion.pQ w) = g (a:ActualCompletion.pQ w)
      rw [map_ratCast,map_ratCast])
  exact RingHom.ext (congrFun eq)

@[instance_reducible]
def dyadicBottomScalarAlgebra (hp : ActualCompletion.prime w = 2) :
    Algebra (ActualCompletion.pQ w) (Bottom v) :=
  (dyadicBottomScalars v w hp).toAlgebra

/-- The actual inclusion of the bottom field into the actual completion
is algebraic over the same Qp used by the canonical Cp embedding. -/
def dyadicBottomIntoAmbient (hp : ActualCompletion.prime w = 2) :
    letI : Algebra (ActualCompletion.pQ w) (Bottom v) := dyadicBottomScalarAlgebra v w hp
    Bottom v →ₐ[ActualCompletion.pQ w] ActualCompletion.localF w := by
  letI : Algebra (ActualCompletion.pQ w) (Bottom v) := dyadicBottomScalarAlgebra v w hp
  exact { ActualCompletion.completedMap v w.maximalIdeal with
    commutes' := fun a => DFunLike.congr_fun (completedMap_comp_dyadicBottomScalars v w hp) a }

theorem bottomToCp_dyadicScalar (hp : ActualCompletion.prime w = 2) (a : ℚ_[2]) :
    bottomToCp v w (dyadicPadicEmbedding v a) =
      algebraMap (ActualCompletion.pQ w) (ActualCompletion.pC w) ((padicPrimeCongr hp).symm a) := by
  let b := (padicPrimeCongr hp).symm a
  have H := DFunLike.congr_fun (completedMap_comp_dyadicBottomScalars v w hp) b
  change ActualCompletion.completedMap v w.maximalIdeal
    (dyadicPadicEmbedding v (padicPrimeCongr hp b)) = ActualCompletion.padicBaseHom w b at H
  rw [show padicPrimeCongr hp b = a from (padicPrimeCongr hp).apply_symm_apply a] at H
  change ActualCompletion.completionToCp w (ActualCompletion.completedMap v w.maximalIdeal
    (dyadicPadicEmbedding v a)) = _
  rw [H]
  exact (ActualCompletion.completionToCp w).commutes b

end Concrete
end
end StrongRudin.Numeric

#print axioms StrongRudin.Numeric.dyadicPadicEmbedding_continuous
#print axioms StrongRudin.Numeric.Concrete.completedMap_comp_dyadicBottomScalars
#print axioms StrongRudin.Numeric.Concrete.bottomToCp_dyadicScalar

#print axioms StrongRudin.Numeric.Concrete.dyadicBottomIntoAmbient
