import StrongRudin.DyadicScalarEmbedding
import StrongRudin.LocalJetBoundedIntegers

namespace StrongRudin.Numeric.Concrete
open StrongRudin.FixedPivot IsDedekindDomain FontaineSource
open scoped NumberField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
  [Algebra K F]
variable (v : HeightOneSpectrum (𝓞 K)) (w : NumberField.FinitePlace F)
  [v.asIdeal.LiesOver dyadicPrime] [w.maximalIdeal.asIdeal.LiesOver v.asIdeal]

local instance jetDyadicPrime : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
local instance jetAmbientPrime (w : NumberField.FinitePlace F) :
    Fact (ActualCompletion.prime w).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime w⟩

/-- Restrict the ambient jet itself; the first-order quotient and its
scalar lift are unchanged. -/
def dyadicBottomJet (hp : ActualCompletion.prime w = 2)
    (J : LocalJet w (ActualCompletion.localF w)) :
    letI : Algebra (ActualCompletion.pQ w) (Bottom v) := dyadicBottomScalarAlgebra v w hp
    LocalJet w (Bottom v) := by
  letI : Algebra (ActualCompletion.pQ w) (Bottom v) := dyadicBottomScalarAlgebra v w hp
  exact J.restrict (dyadicBottomIntoAmbient v w hp)

/-- In particular the canonical ambient embedding gives the canonical
jet on the very same dyadic bottom field. -/
def canonicalDyadicBottomJet (hp : ActualCompletion.prime w = 2) :
    letI : Algebra (ActualCompletion.pQ w) (Bottom v) := dyadicBottomScalarAlgebra v w hp
    LocalJet w (Bottom v) :=
  dyadicBottomJet v w hp (localJetOfFinite (v:=w) (ActualCompletion.completionToCp w))

theorem canonicalDyadicBottomJet_emb_apply (hp : ActualCompletion.prime w = 2)
    (a : Bottom v) :
    letI : Algebra (ActualCompletion.pQ w) (Bottom v) := dyadicBottomScalarAlgebra v w hp
    (canonicalDyadicBottomJet v w hp).emb a = bottomToCp v w a := rfl

/-- The genuine Z₂ scalar image used by the integral basis is bounded
for the restricted quotient, with even the bound 1 available. -/
theorem dyadicBottomJet_int_mem_bounded (hp : ActualCompletion.prime w = 2)
    (J : LocalJet w (ActualCompletion.localF w)) (B : ℝ) (hB : 1 ≤ B) (c : ℤ_[2]) :
    letI : Algebra (ActualCompletion.pQ w) (Bottom v) := dyadicBottomScalarAlgebra v w hp
    dyadicPadicEmbedding v c ∈ (dyadicBottomJet v w hp J).boundedIntegers B hB := by
  let : Algebra (ActualCompletion.pQ w) (Bottom v) := dyadicBottomScalarAlgebra v w hp
  let c' := padicIntPrimeCongr hp.symm c
  have H := (dyadicBottomJet v w hp J).padicInt_mem_bounded B hB c'
  change dyadicPadicEmbedding v (padicPrimeCongr hp (c':ActualCompletion.pQ w)) ∈ _ at H
  rw [padicPrimeCongr_int,padicIntPrimeCongr_comp_symm] at H
  exact H

theorem canonicalDyadicBottomJet_int_mem_bounded (hp : ActualCompletion.prime w = 2)
    (B : ℝ) (hB : 1 ≤ B) (c : ℤ_[2]) :
    letI : Algebra (ActualCompletion.pQ w) (Bottom v) := dyadicBottomScalarAlgebra v w hp
    dyadicPadicEmbedding v c ∈ (canonicalDyadicBottomJet v w hp).boundedIntegers B hB :=
  dyadicBottomJet_int_mem_bounded v w hp _ B hB c

end
end StrongRudin.Numeric.Concrete

#print axioms StrongRudin.Numeric.Concrete.canonicalDyadicBottomJet_emb_apply
#print axioms StrongRudin.Numeric.Concrete.dyadicBottomJet_int_mem_bounded
