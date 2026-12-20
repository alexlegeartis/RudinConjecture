import StrongRudin.Primes
import Mathlib.Data.Nat.Factorization.Basic

/-! Lower bound for the weight of the sign columns. The finite seed is
checked with the kernel. For larger sets, primes above three use at
most one of each three consecutive integers starting at a multiple of three. -/
namespace StrongRudin
open Finset Real

private theorem prime_slot {p : ℕ} (h : 2 < p ∧ Nat.Prime p) :
    p = 3 ∨ (5 ≤ p ∧ p % 2 = 1 ∧ p % 3 ≠ 0) := by
  have ho := h.2.odd_of_ne_two (by omega)
  have h2 : p % 2 = 1 := Nat.odd_iff.mp ho
  by_cases e : p = 3
  · exact .inl e
  · refine .inr ⟨by omega,h2,fun h3 => e ?_⟩
    have hd := (Nat.dvd_prime h.2).mp (Nat.dvd_of_mod_eq_zero h3)
    omega

private theorem prime_spacing {S : Finset ℕ} (hp : OddPrimes S)
    (ne : S.Nonempty) : 3*S.card ≤ S.max' ne + 3 := by
  let f := fun p : ℕ => if p = 3 then 0 else p/3
  have count : S.card ≤ (range (S.max' ne / 3 + 1)).card := by
    apply card_le_card_of_injOn f
    · intro p h
      have b := S.le_max' p h
      change f p ∈ range _
      rw [mem_range]
      dsimp [f]
      split <;> omega
    · intro p h q k e
      have a := prime_slot (hp p h)
      have b := prime_slot (hp q k)
      dsimp [f] at e
      split at e <;> split at e <;> omega
  rw [card_range] at count
  omega

private theorem log_step {x y : ℝ} (hx : 32 ≤ x) (hy : 3*x-3 ≤ y) :
    (x+1)*log (x+1) ≤ x*log x + log y := by
  have xp : 0 < x := by linarith
  have xe : (x+1)*exp 1 ≤ y := by
    nlinarith [exp_one_lt_d9]
  have hl := log_le_log (by positivity) xe
  rw [log_mul (by positivity) (by positivity), log_exp] at hl
  have hm := log_le_sub_one_of_pos (show 0 < (x+1)/x by positivity)
  rw [log_div (by positivity) xp.ne', le_sub_iff_add_le, le_div_iff₀ xp] at hm
  linarith

set_option maxRecDepth 4000 in
private theorem weight_seed : (sieve 132).length = 31 ∧ 32^32 ≤ 2*(sieve 132).prod := by
  decide +kernel

/-- The initial factor two accounts for the dyadic column. -/
theorem odd_weight {n : ℕ} (hn : 31 ≤ n) (S : Finset ℕ) (hp : OddPrimes S)
    (hc : S.card = n) :
    ((n:ℝ)+1)*log (n+1) ≤ log (2*(↑(∏ p ∈ S, p):ℝ)) := by
  induction n, hn using Nat.le_induction generalizing S with
  | base =>
    have h := weight_seed.2.trans (Nat.mul_le_mul_left 2
      (sieve_product hp (hc.trans weight_seed.1.symm)))
    have h' : (32:ℝ)^32 ≤ 2*(↑(∏ p ∈ S, p):ℝ) := by exact_mod_cast h
    have hl := log_le_log (by positivity) h'
    rw [log_pow] at hl
    norm_num at hl ⊢
    exact hl
  | succ n hn ih =>
    have hne : S.Nonempty := card_pos.mp (by omega)
    let p := S.max' hne
    have mem : p ∈ S := S.max'_mem hne
    have hs : OddPrimes (S.erase p) := fun q h => hp q (mem_of_mem_erase h)
    have prev := ih _ hs (by rw [card_erase_of_mem mem,hc];omega)
    have hsp : 3*(n+1) ≤ p + 3 := hc ▸ prime_spacing hp hne
    have hreal : (3:ℝ)*(n+1) ≤ (p:ℝ)+3 := by exact_mod_cast hsp
    have h32 : (32:ℝ) ≤ n+1 := by exact_mod_cast (show 32 ≤ n+1 by omega)
    have hpos : 0 < ∏ q ∈ S.erase p, q := prod_pos fun q h => (hs q h).2.pos
    have pp := (hp p mem).2.pos
    rw [Nat.cast_succ, ← prod_erase_mul _ _ mem, Nat.cast_mul, ← mul_assoc,
      log_mul (by positivity) (by positivity)]
    exact (log_step h32 (y := p) (by linarith)).trans (add_le_add_left prev _)

/-- For even Q with at least 32 prime factors the total logarithmic
weight is at least s log s, where s counts distinct primes. -/
theorem prime_weight {Q : ℕ} (hq : 0 < Q) (he : 2 ∣ Q)
    (hs : 32 ≤ Q.primeFactors.card) :
    (Q.primeFactors.card:ℝ)*log Q.primeFactors.card ≤ log Q := by
  have ht : 2 ∈ Q.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two,he,hq.ne'⟩
  let S := Q.primeFactors.erase 2
  have hcard : S.card + 1 = Q.primeFactors.card := card_erase_add_one ht
  have hp : OddPrimes S := by
    intro p h
    obtain ⟨hn,hp⟩ := mem_erase.mp h
    have pr := Nat.prime_of_mem_primeFactors hp
    exact ⟨lt_of_le_of_ne pr.two_le hn.symm,pr⟩
  have lp : 0 < ∏ p ∈ S, p := prod_pos fun p h => (hp p h).2.pos
  have w := odd_weight (n := S.card) (by omega) S hp rfl
  have l := Nat.le_of_dvd hq (Nat.prod_primeFactors_dvd Q)
  rw [← mul_prod_erase _ _ ht] at l
  have bound : (2:ℝ)*(↑(∏ p ∈ S, p):ℝ) ≤ Q := by exact_mod_cast l
  rw [← hcard, Nat.cast_add, Nat.cast_one]
  exact w.trans (log_le_log (by positivity) bound)

end StrongRudin
