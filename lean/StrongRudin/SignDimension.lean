import StrongRudin.SignGram
import StrongRudin.PrimeWeight
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-! Dimension of the actual odd sign columns. The only additional
arithmetic estimate required here is the three-column bound K ≤ 8s. -/
noncomputable section
namespace StrongRudin.RootData
open Finset Real Submodule

variable {K : ℕ} {q a : ℤ} (d : RootData K q a)

def oddFactors := d.Q.primeFactors.erase 2

theorem odd_primes : OddPrimes d.oddFactors := by
  intro p h
  obtain ⟨ne,hp⟩ := mem_erase.mp h
  have pr := Nat.prime_of_mem_primeFactors hp
  exact ⟨lt_of_le_of_ne pr.two_le ne.symm,pr⟩

theorem odd_card : d.oddFactors.card + 1 = d.Q.primeFactors.card :=
  card_erase_add_one d.two_mem

private theorem column_decomposition {ι : Type} [Fintype ι]
    (v : ι → Fin K → ℝ)
    (contains : ∀ p ∈ d.oddFactors, d.column p ∈ span ℝ (Set.range v))
    (j : Fin K) :
    ∃ (b : ℝ) (c : ι → ℝ), ∀ i,
      d.gram i j = b*d.column 2 i + ∑ t, c t * v t i := by
  have mem : (∑ p ∈ d.oddFactors, (d.weight p * d.column p j) • d.column p) ∈
      span ℝ (Set.range v) :=
    Submodule.sum_mem _ (fun p hp => Submodule.smul_mem _ _ (contains p hp))
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp mem
  refine ⟨d.weight 2 * d.column 2 j,c,?_⟩
  intro i
  have e := congrFun hc i
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at e
  unfold gram
  rw [← add_sum_erase _ _ d.two_mem, e]
  rfl

private theorem rank_small {ι : Type} [Fintype ι]
    (hk : 249 ≤ K) (coarse : K ≤ 8*d.Q.primeFactors.card)
    (v : ι → Fin K → ℝ)
    (contains : ∀ p ∈ d.oddFactors, d.column p ∈ span ℝ (Set.range v))
    (size : Fintype.card ι + 1 ≤ d.Q.primeFactors.card) :
    K ≤ Fintype.card ι + 5 := by
  have kp : 0 < K := by omega
  exact odd_sign_rank hk coarse size (Y := radius K) rfl
    (prime_weight d.positive d.even (by omega)) (d.shift_nonneg kp)
    d.gram (d.column 2) v d.gram_diag (fun _ _ h => d.centered kp h)
    (d.column_decomposition v contains)

/-- The step has at least K-4 distinct prime divisors. -/
theorem many_primes (hk : 249 ≤ K) (coarse : K ≤ 8*d.Q.primeFactors.card) :
    K ≤ d.Q.primeFactors.card + 4 := by
  let v : d.oddFactors → Fin K → ℝ := fun p => d.column p
  have hv (p) (hp : p ∈ d.oddFactors) : d.column p ∈ span ℝ (Set.range v) :=
    subset_span ⟨⟨p,hp⟩,rfl⟩
  have card : Fintype.card d.oddFactors + 1 = d.Q.primeFactors.card := by
    rw [Fintype.card_coe, d.odd_card]
  have := d.rank_small hk coarse v hv card.le
  omega

/-- The lower bound holds for any spanning family, including one
containing extra columns from the polynomial part of the minor. -/
theorem spanning_bound {ι : Type} [Fintype ι]
    (hk : 249 ≤ K) (coarse : K ≤ 8*d.Q.primeFactors.card)
    (v : ι → Fin K → ℝ)
    (contains : ∀ p ∈ d.oddFactors, d.column p ∈ span ℝ (Set.range v)) :
    K ≤ Fintype.card ι + 5 := by
  by_cases size : Fintype.card ι + 1 ≤ d.Q.primeFactors.card
  · exact d.rank_small hk coarse v contains size
  have := d.many_primes hk coarse
  omega

/-- Select at least K-5 linearly independent odd sign columns. -/
theorem independent_signs (hk : 249 ≤ K) (coarse : K ≤ 8*d.Q.primeFactors.card) :
    ∃ S : Finset ℕ, S ⊆ d.oddFactors ∧ K ≤ S.card + 5 ∧
      LinearIndepOn ℝ d.column (S : Set ℕ) := by
  classical
  obtain ⟨b,sub,_,all,ind⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℝ d.column) (Set.empty_subset (↑d.oddFactors : Set ℕ))
  let S := (d.oddFactors.finite_toSet.subset sub).toFinset
  have eq : (S : Set ℕ) = b := Set.Finite.coe_toFinset _
  let v : S → Fin K → ℝ := fun p => d.column p
  have span_eq : Set.range v = d.column '' b := by
    rw [← eq, Set.image_eq_range]
    rfl
  have gen (p) (hp : p ∈ d.oddFactors) : d.column p ∈ span ℝ (Set.range v) := by
    rw [span_eq]
    exact all ⟨p,hp,rfl⟩
  have h := d.spanning_bound hk coarse v gen
  rw [Fintype.card_coe] at h
  refine ⟨S,?_,h,eq.symm ▸ ind⟩
  intro p hp
  exact sub (show p ∈ b by rw [← eq];exact hp)

end StrongRudin.RootData
