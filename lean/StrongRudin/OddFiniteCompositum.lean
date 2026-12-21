import StrongRudin.UniformizerRadicalRamification
import Mathlib.FieldTheory.AlgebraicClosure

open scoped IntermediateField
namespace StrongRudin

/-- Choose the needed auxiliary radical in the closure of the actual root
field, then restrict to the finite simple compositum, rather than the closure. -/
theorem oddChooseFiniteCompositum
    {K T : Type*} [Field K] [Field T] [Algebra K T] [FiniteDimensional K T]
    (π : K) (k : ℕ) (hk : 0 < k) :
    ∃ (M : IntermediateField T (AlgebraicClosure T)) (r : M),
      r^k = algebraMap K M π ∧ FiniteDimensional K M ∧ T⟮r⟯ = ⊤ ∧
      (let U := K⟮r⟯
       ∃ s : U, algebraMap U M s = r ∧ s^k = algebraMap K U π ∧ K⟮s⟯ = ⊤) := by
  let E := AlgebraicClosure T
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (algebraMap K E π) hk
  let M : IntermediateField T E := T⟮r⟯
  let rM : M := ⟨r, IntermediateField.mem_adjoin_simple_self T r⟩
  have hrM : rM^k = algebraMap K M π := by
    apply Subtype.ext
    change r^k = algebraMap K E π
    exact hr
  have : FiniteDimensional T M := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsIntegral.isIntegral r)
  have : FiniteDimensional K M := FiniteDimensional.trans K T M
  have hg : T⟮rM⟯ = ⊤ := by
    apply (IntermediateField.lift_injective M)
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]
  refine ⟨M,rM,hrM,inferInstance,hg,?_⟩
  let U := K⟮rM⟯
  let s : U := ⟨rM, IntermediateField.mem_adjoin_simple_self K rM⟩
  refine ⟨s,rfl,?_,?_⟩
  · apply Subtype.ext
    exact hrM
  · apply (IntermediateField.lift_injective U)
    rw [IntermediateField.lift_adjoin_simple, IntermediateField.lift_top]

/-- The very same finite compositum is generated over the uniformizer-root
side by the image of the prescribed generator, not an unrelated root. -/
theorem oddCompositumSwapGenerator
    {K T M : Type*} [Field K] [Field T] [Field M]
    [Algebra K T] [Algebra T M] [Algebra K M] [IsScalarTower K T M]
    (t : T) (r : M) (ht : K⟮t⟯ = ⊤) (hr : T⟮r⟯ = ⊤) :
    (↥K⟮r⟯)⟮algebraMap T M t⟯ = ⊤ := by
  let U := K⟮r⟯
  let S : IntermediateField U M := U⟮algebraMap T M t⟯
  let f := IsScalarTower.toAlgHom K T M
  have htS : algebraMap T M t ∈ S := IntermediateField.mem_adjoin_simple_self _ _
  have hTs : ∀ x : T, algebraMap T M x ∈ S := by
    have hc : K⟮t⟯ ≤ (S.restrictScalars K).comap f :=
      IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr htS)
    rw [ht] at hc
    intro x
    exact hc (show x ∈ (⊤ : IntermediateField K T) from trivial)
  let ST : IntermediateField T M := { S.toSubfield with algebraMap_mem' := hTs }
  have hrS : r ∈ ST := by
    exact S.algebraMap_mem ⟨r, IntermediateField.mem_adjoin_simple_self K r⟩
  have hST : T⟮r⟯ ≤ ST := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hrS)
  rw [hr] at hST
  apply top_unique
  intro x hx
  exact hST (show x ∈ (⊤ : IntermediateField T M) from trivial)

/-- Signed uniformizer factorization in the actual selected number-field valuation. -/
theorem oddActualUniformizerFactor {A K : Type*} [CommRing A]
    [IsDedekindDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
    (v : IsDedekindDomain.HeightOneSpectrum A) {a π : K} (ha : a ≠ 0)
    (hp : v.valuation K π = WithZero.exp (-1 : ℤ)) :
    ∃ (m : ℤ) (u : K), m = - (v.valuation K a).log ∧ a = π^m*u ∧ v.valuation K u = 1 := by
  let m := - (v.valuation K a).log
  have hv : v.valuation K a ≠ 0 := (v.valuation K).ne_zero_iff.mpr ha
  have hπ : π ≠ 0 := (v.valuation K).ne_zero_iff.mp (hp ▸ WithZero.exp_ne_zero)
  let u := a / π^m
  refine ⟨m,u,rfl,?_,?_⟩
  · dsimp [u]
    rw [mul_comm, div_mul_cancel₀ _ (zpow_ne_zero _ hπ)]
  · change v.valuation K (a / π^m) = 1
    rw [map_div₀, map_zpow₀]
    have hh : (v.valuation K π)^m = v.valuation K a := by
      have hz : (v.valuation K π)^m ≠ 0 := zpow_ne_zero _ ((v.valuation K).ne_zero_iff.mpr hπ)
      rw [← WithZero.exp_log hz, ← WithZero.exp_log hv]
      congr 1
      rw [WithZero.log_zpow, hp, WithZero.log_exp]
      simp [m]
    rw [hh, div_self hv]

#print axioms StrongRudin.oddActualUniformizerFactor
#print axioms StrongRudin.oddCompositumSwapGenerator
#print axioms StrongRudin.oddChooseFiniteCompositum
end StrongRudin
