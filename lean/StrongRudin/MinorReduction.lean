import StrongRudin.EightRecords
import StrongRudin.NonzeroMinor

/-! Reduce the determinant input to the three-column bound and two estimates for the selected minor. -/
namespace StrongRudin

/-- The weaker consequence of the three-column estimate needed here. -/
def ThreeColumnBound : Prop :=
  ∀ {N K : ℕ} {q a : ℤ}, Short N K q a → 249 ≤ K →
    ∀ d : RootData K q a, K ≤ 8 * d.Q.primeFactors.card

/-- Divisibility and size estimates only for the explicit matrix
constructed from the square hits and the selected odd primes. -/
def MinorEstimates : Prop :=
  ∀ {N K : ℕ} {q a : ℤ}, Short N K q a → 249 ≤ K →
    ∀ (d : RootData K q a) (S : Finset ℕ), S ⊆ d.oddFactors → S.card = K-11 →
    ∀ f : RootData.Index S → Fin K, Function.Injective f → (d.minor S f).det ≠ 0 →
    divisibilityBound K S ≤ Real.log |((d.minor S f).det : ℝ)| ∧
    Real.log |((d.minor S f).det : ℝ)| ≤ hadamardBound K (Real.log q)

theorem determinant_of_minor_estimates (coarse : ThreeColumnBound)
    (bounds : MinorEstimates) : Determinant := by
  intro N K q a h _ hk
  obtain ⟨d⟩ := h.root_data
  obtain ⟨S,sub,card,f,inj,nz⟩ := d.nonzero_minor hk (coarse h hk d)
  exact ⟨S, _, fun p hp => d.odd_primes p (sub hp), card, nz,
    bounds h hk d S sub card f inj nz⟩

theorem strong_and_super_of_minors (base : EightRecords)
    (early : Certificate 8 12)
    (windows : Certificate 20 101)
    (coarse : ThreeColumnBound) (bounds : MinorEstimates) (upper : Upper) :
    Claim ∧ SuperClaim :=
  strong_and_super_of_records base early windows
    (determinant_of_minor_estimates coarse bounds) upper

end StrongRudin
