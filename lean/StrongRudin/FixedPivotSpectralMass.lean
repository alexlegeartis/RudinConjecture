import StrongRudin.FixedPivotCompletionDegree
import StrongRudin.FixedPivotSpectralPaper

namespace StrongRudin.FixedPivot
open scoped NumberField ActualCompletion
open IsDedekindDomain
noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- The paper's absolute local degree at v, for the very Qp algebra
used by its pivot statements, is the product of the global e and f. -/
theorem actual_padicLocalFinrank_eq_ef (v : NumberField.FinitePlace F) :
    let : Fact (NumberFieldWeights.p v).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
    Module.finrank (ActualCompletion.pQ v) (ActualCompletion.localF v) =
      NumberFieldWeights.e v * NumberFieldWeights.f v := by
  let : Fact (NumberFieldWeights.p v).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
  let p : {p : ℕ // p.Prime} := ⟨NumberFieldWeights.p v, Fact.out⟩
  let v0 : HeightOneSpectrum ℤ := (Rat.HeightOneSpectrum.primesEquiv (R := ℤ)).symm p
  have hv : v0.asIdeal = Ideal.span {(p.val:ℤ)} := by
    change (Ideal.span {(p.val:ℤ)}).map (Rat.IsIntegralClosure.intEquiv ℤ).symm = _
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  let : v.maximalIdeal.asIdeal.LiesOver v0.asIdeal :=
    ⟨hv.trans ((Int.span_natAbs _).trans (Ideal.span_singleton_generator _))⟩
  let i : ActualCompletion.pQ v ≃A[ℚ] v0.adicCompletion ℚ := Padic.adicCompletionEquiv ℤ p
  have hi := Algebra.finrank_eq_of_equiv_equiv i.toRingEquiv
    (RingEquiv.refl (ActualCompletion.localF v)) (by rfl)
  let : FiniteDimensional (v0.adicCompletion ℚ) (ActualCompletion.localF v) :=
    FiniteDimensional.of_finrank_pos (hi ▸ (Module.finrank_pos (R := ActualCompletion.pQ v)
      (M := ActualCompletion.localF v)))
  exact hi.trans (ActualCompletion.completed_finrank_eq_ef (K := ℚ) (L := F) v0 v.maximalIdeal)

/-- No independent identification of paperMass is needed. -/
theorem actual_paperMass_eq (v : NumberField.FinitePlace F) :
    SpectralPaper.paperMass v = (GlobalFinitePlaces.ofNumberField F).mass v := by
  unfold SpectralPaper.paperMass
  rw [actual_padicLocalFinrank_eq_ef, NumberFieldWeights.mass_eq_absolute_ef]
  simp only [Nat.cast_mul]

#print axioms actual_paperMass_eq
end
end StrongRudin.FixedPivot
