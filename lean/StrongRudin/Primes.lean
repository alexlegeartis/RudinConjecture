import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
namespace StrongRudin
open Finset

/-- A superset of the odd primes below k. For the lower bounds we only
need the inclusion, the cardinality and the product. -/
def sieve (k : ℕ) := (List.range k).filter fun p =>
  if p ≤ 37 then decide (2 < p ∧ Nat.Prime p) else decide (Nat.gcd p (Nat.factorial 37) = 1)

theorem small_sieve : (sieve 62).length = 17 ∧ 4*10^23 ≤ 8*(sieve 62).prod := by decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem large_sieve : (sieve 1500).length = 238 ∧ 2^2108 ≤ (sieve 1500).prod := by decide +kernel

def OddPrimes (S : Finset ℕ) : Prop := ∀ p ∈ S, 2 < p ∧ Nat.Prime p

private theorem in_sieve {p k : ℕ} (hlt : p < k) (h : 2 < p ∧ Nat.Prime p) :
    p ∈ (sieve k).toFinset := by
  simp only [sieve, List.mem_toFinset, List.mem_filter, List.mem_range]
  refine ⟨hlt, ?_⟩
  split
  · exact decide_eq_true h
  next h37 =>
    apply decide_eq_true
    apply h.2.coprime_iff_not_dvd.mpr
    suffices ∀ n < p, ¬p ∣ Nat.factorial n from this 37 (by omega)
    intro n
    induction n with
    | zero => exact fun _ => by simpa using h.2.not_dvd_one
    | succ n ih =>
      intro hn hdiv
      rw [Nat.factorial_succ] at hdiv
      exact (h.2.dvd_mul.mp hdiv).elim
        (Nat.not_dvd_of_pos_of_lt (by omega) hn) (ih (by omega))

/-- Exchange any missing small primes for numbers at least k. -/
theorem sieve_product {k : ℕ} {S : Finset ℕ} (hp : OddPrimes S)
    (hc : S.card = (sieve k).length) : (sieve k).prod ≤ ∏ p ∈ S, p := by
  let A := (sieve k).toFinset
  have hn : (sieve k).Nodup := List.nodup_range.filter _
  have ha : A.card = S.card := (List.toFinset_card_of_nodup hn).trans hc.symm
  have le₁ : (∏ p ∈ A \ S, p) ≤ k ^ (A \ S).card := by
    rw [← prod_const]
    apply prod_le_prod (by intros; omega)
    intro p h
    have h' : p ∈ sieve k := List.mem_toFinset.mp (mem_sdiff.mp h).1
    exact (List.mem_range.mp (List.mem_filter.mp h').1).le
  have le₂ : k ^ (S \ A).card ≤ ∏ p ∈ S \ A, p := by
    rw [← prod_const]
    apply prod_le_prod (by intros; omega)
    intro p h
    exact le_of_not_gt fun lt => (mem_sdiff.mp h).2 (in_sieve lt (hp p (mem_sdiff.mp h).1))
  rw [card_sdiff_comm ha] at le₁
  have he : (sieve k).prod = ∏ p ∈ A, p := by
    simpa [A] using (List.prod_toFinset id hn).symm
  rw [he, ← prod_sdiff (inter_subset_left (s₁ := A) (s₂ := S)),
    ← prod_sdiff (inter_subset_right (s₁ := A) (s₂ := S)),
    sdiff_inter_self_left, sdiff_inter_self_right]
  exact Nat.mul_le_mul_right _ (le₁.trans le₂)

theorem prime_floor {q : ℤ} (hq : 0 < q) {S : Finset ℕ} (hp : OddPrimes S)
    (hc : S.card = 17) (hd : (8:ℤ)*(↑(∏ p ∈ S, p) : ℤ) ∣ q) :
    400000000000000000000000 ≤ q := by
  have hl := small_sieve.2.trans (Nat.mul_le_mul_left 8 (sieve_product hp
    (hc.trans small_sieve.1.symm)))
  apply le_trans _ (Int.le_of_dvd hq hd)
  exact_mod_cast hl

theorem large_product {S : Finset ℕ} (hp : OddPrimes S) (hc : S.card = 238) :
    2^2108 ≤ ∏ p ∈ S, p :=
  large_sieve.2.trans (sieve_product hp (hc.trans large_sieve.1.symm))

theorem large_max {S : Finset ℕ} (hp : OddPrimes S) (hc : 238 < S.card)
    (hne : S.Nonempty) : 1500 ≤ S.max' hne ∧ S.card ≤ S.max' hne + 1 := by
  constructor
  · by_contra! h
    have hs : S ⊆ (sieve 1500).toFinset := fun p ha =>
      in_sieve (lt_of_le_of_lt (S.le_max' p ha) h) (hp p ha)
    have hh := card_le_card hs
    rw [List.toFinset_card_of_nodup (show (sieve 1500).Nodup from List.nodup_range.filter _),
      large_sieve.1] at hh
    omega
  · have hs : S ⊆ range (S.max' hne + 1) := fun p ha =>
      mem_range.mpr (Nat.lt_succ_of_le (S.le_max' p ha))
    simpa only [card_range] using card_le_card hs

end StrongRudin
