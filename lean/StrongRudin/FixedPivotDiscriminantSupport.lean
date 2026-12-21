import StrongRudin.FixedPivotCompletionWeights
import Mathlib.NumberTheory.NumberField.Discriminant.Different

namespace StrongRudin.FixedPivot.NumberFieldWeights
open scoped NumberField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- The rational primes which may ramify are covered by a single finite set. -/
def discrSupport (F : Type*) [Field F] [NumberField F] : Finset ℕ :=
  (NumberField.discr F).natAbs.divisors

theorem unramifiedAt_of_off_discrSupport (v : NumberField.FinitePlace F)
    (hv : p v ∉ discrSupport F) :
    Algebra.IsUnramifiedAt ℤ v.maximalIdeal.asIdeal := by
  have hprime : Prime (p v : ℤ) :=
    Nat.prime_iff_prime_int.mp (GlobalFinitePlaces.rationalPrime_prime v)
  have hdvd : ¬ (p v : ℤ) ∣ NumberField.discr F := by
    intro hd
    apply hv
    apply Nat.mem_divisors.mpr
    exact ⟨by simpa using Int.natAbs_dvd_natAbs.mpr hd,
      Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero F)⟩
  have hlie : v.maximalIdeal.asIdeal.LiesOver (Ideal.span {(p v : ℤ)}) :=
    ⟨(Int.span_natAbs _).trans (Ideal.span_singleton_generator _)⟩
  exact (NumberField.not_dvd_discr_iff_forall_liesOver F (𝓞 F) hprime).mp hdvd _
    v.maximalIdeal.isMaximal hlie

theorem e_eq_one_of_off_discrSupport (v : NumberField.FinitePlace F)
    (hv : p v ∉ discrSupport F) : e v = 1 := by
  let _ := v.maximalIdeal.isPrime
  let _ := unramifiedAt_of_off_discrSupport v hv
  exact Ideal.ramificationIdx_eq_one v.maximalIdeal.asIdeal ℤ

/-- Retaining the discriminant primes makes every omitted place odd and unramified. -/
theorem off_augmented_window_unramified {ι : Type*}
    (f : ι → F) (ex : Set ℕ) {v : NumberField.FinitePlace F}
    (hv : v ∉ (GlobalFinitePlaces.ofNumberField F).retainedPlaces f
      (ex ∪ ↑(discrSupport F))) : p v ≠ 2 ∧ e v = 1 := by
  have hp := (GlobalFinitePlaces.ofNumberField F).off_support_prime f _ hv
  exact ⟨hp.1,e_eq_one_of_off_discrSupport v (fun h => hp.2 (Or.inr h))⟩

#print axioms e_eq_one_of_off_discrSupport
#print axioms off_augmented_window_unramified
end
end StrongRudin.FixedPivot.NumberFieldWeights
