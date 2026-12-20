import StrongRudin.MinorReduction
import Mathlib.Tactic.Ring

namespace StrongRudin.MinorLower
open Finset

/-- Each selected row supplies an independent copy of the divisor to every
Leibniz term. The transpose puts the fixed row indices outside the permutation. -/
theorem pow_card_dvd_det_of_rows {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (m : ℤ) (T : Finset ι)
    (hT : ∀ i ∈ T, ∀ j, m ∣ A i j) :
    m^T.card ∣ A.det := by
  classical
  rw [← Matrix.det_transpose A, Matrix.det_apply']
  apply Finset.dvd_sum
  intro σ _
  apply dvd_mul_of_dvd_right
  change m^T.card ∣ ∏ i : ι, A i (σ i)
  have h := Finset.prod_dvd_prod_of_dvd (s := T) (fun _ => m) (fun i => A i (σ i))
    (fun i hi => hT i hi (σ i))
  rw [prod_const] at h
  exact h.trans (Finset.prod_dvd_prod_of_subset T univ (fun i => A i (σ i)) (subset_univ _))

private def liftCoeff (a q : ℤ) (j : Fin 6) : ℤ :=
  if j.val = 0 then 256*a^5 else
  if j.val = 1 then -128*a^4*q else
  if j.val = 2 then 96*a^3*q^2 else
  if j.val = 3 then -80*a^2*q^3 else
  if j.val = 4 then 70*a*q^4 else -63*q^5

private theorem lift_combo (a q x n : ℤ) :
    (∑ j : Fin 6, liftCoeff a q j * (x*n^j.val)) = x * liftPoly a (q*n) := by
  norm_num [Fin.sum_univ_succ,Fin.val_succ,liftCoeff,liftPoly]
  ring

end StrongRudin.MinorLower

namespace StrongRudin.RootData
open Finset Real MinorLower
variable {K : ℕ} {a q : ℤ} (d : RootData K q a)

private theorem odd_mem_factors {p : ℕ} (h : p ∈ d.oddFactors) : p ∈ d.Q.primeFactors :=
  (mem_erase.mp h).2

private theorem odd_lift_unit {p : ℕ} (hp : p ∈ d.oddFactors) :
    ¬ (p:ℤ) ∣ 256*d.b^11 := by
  have hgt : (2:ℤ) < p := by exact_mod_cast (d.odd_primes p hp).1
  have prime := Nat.prime_iff_prime_int.mp (d.odd_primes p hp).2
  have h2 : ¬ (p:ℤ) ∣ 2 := by
    intro hd
    exact hgt.not_ge (Int.le_of_dvd (by decide : (0:ℤ) < 2) hd)
  intro h
  rcases prime.dvd_mul.mp h with h | h
  · rw [show (256:ℤ) = 2^8 by norm_num] at h
    exact h2 (prime.dvd_of_dvd_pow h)
  · exact d.prime_not_base (d.odd_mem_factors hp) (prime.dvd_of_dvd_pow h)

/-- The lift for an actual selected odd prime gives its full sixth block power,
not just p^6. Replace one sign row by the lifted congruence and cancel the p-unit. -/
theorem minor_prime_power_dvd {S : Finset ℕ} (sub : S ⊆ d.oddFactors)
    (f : Index S → Fin K) (p : S) :
    (d.block p.val:ℤ)^6 ∣ (d.minor S f).det := by
  classical
  let A := d.minor S f
  let c : Index S → ℤ :=
    Sum.elim (fun i => -MinorLower.liftCoeff a q i)
      (fun r : S => if r = p then 256*d.b^11 else 0)
  let t : Index S := Sum.inr p
  let B := A.updateRow t (∑ i, c i • A i)
  have hdet : B.det = (256*d.b^11)*A.det := by
    simpa [B,t,c,smul_eq_mul] using Matrix.det_updateRow_sum A t c
  have row (j : Index S) : B t j =
      (256*d.b^11)*d.sign p.val (f j) - d.x (f j)*liftPoly a (q*d.n (f j)) := by
    rw [show B t = ∑ i, c i • A i by exact Matrix.updateRow_self]
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Fintype.sum_sum_type]
    have left : (∑ i : Fin 6, c (Sum.inl i)*A (Sum.inl i) j) =
         -(d.x (f j)*liftPoly a (q*d.n (f j))) := by
      change (∑ i : Fin 6, (-MinorLower.liftCoeff a q i)*(d.x (f j) * (d.n (f j):ℤ)^i.val)) = _
      simp only [neg_mul, sum_neg_distrib, MinorLower.lift_combo]
    have right : (∑ r : S, c (Sum.inr r)*A (Sum.inr r) j) = (256*d.b^11)*d.sign p.val (f j) := by
      change (∑ r : S, (if r = p then 256*d.b^11 else 0)*d.sign r.val (f j)) = _
      simp only [ite_mul,zero_mul,Finset.sum_ite_eq']
      simp
    rw [left,right]
    ring
  have hh : (d.block p.val:ℤ)^6 ∣ B.det := by
    have H := MinorLower.pow_card_dvd_det_of_rows B ((d.block p.val:ℤ)^6) {t} (by
      intro i hi j
      rw [mem_singleton.mp hi,row]
      exact d.lifted (d.odd_mem_factors (sub p.property)) (f j))
    simpa using H
  rw [hdet] at hh
  have pp := Nat.prime_iff_prime_int.mp (d.odd_primes p.val (sub p.property)).2
  simp only [block,Nat.cast_pow,← pow_mul] at hh ⊢
  exact pp.pow_dvd_of_dvd_mul_left _ (d.odd_lift_unit (sub p.property)) hh

/-- One sign row anchors the even row differences. There are exactly K−12 of
the other sign rows; the six polynomial rows stay untouched. -/
theorem minor_two_power_dvd (hk : 249 ≤ K) {S : Finset ℕ} (hc : S.card = K-11)
    (f : Index S → Fin K) : (2:ℤ)^(K-12) ∣ (d.minor S f).det := by
  classical
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < S.card by omega)
  let z : S := ⟨p,hp⟩
  let t : Index S := Sum.inr z
  let T : Finset (Index S) := (univ.erase z).map Function.Embedding.inr
  let A := d.minor S f
  let c : Index S → ℤ := Sum.elim (fun _ => 0) (fun j : S => if j = z then 0 else -1)
  let B : Matrix (Index S) (Index S) ℤ := Matrix.of fun i j => A i j + c i * A t j
  have cz : c t = 0 := if_pos rfl
  have hdet : B.det = A.det :=
    Matrix.det_eq_of_forall_row_eq_smul_add_const c t cz (fun _ _ => rfl)
  have card : T.card = K-12 := by
    change (Finset.map Function.Embedding.inr (univ.erase z)).card = K-12
    rw [card_map,card_erase_of_mem (mem_univ z),card_univ,Fintype.card_coe,hc]
    omega
  have evenRows (i : Index S) (hi : i ∈ T) (j : Index S) : (2:ℤ) ∣ B i j := by
    obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi
    have ne := Finset.ne_of_mem_erase hr
    change (2:ℤ) ∣ d.sign r.val (f j) + (if r = z then 0 else -1)*d.sign z.val (f j)
    rw [if_neg ne]
    rcases d.sign_cases r.val (f j) with hr1|hr1 <;>
      rcases d.sign_cases z.val (f j) with hz1|hz1 <;> norm_num [hr1,hz1]
  exact (hdet ▸ card ▸ MinorLower.pow_card_dvd_det_of_rows B 2 T evenRows)

/-- Combine the actual distinct odd prime factors and the anchored even power,
without discarding the exponents e_p from the quarter step. -/
theorem minor_full_factor_dvd (hk : 249 ≤ K) {S : Finset ℕ} (sub : S ⊆ d.oddFactors)
    (hc : S.card = K-11) (f : Index S → Fin K) :
    (2:ℤ)^(K-12)*(∏ p ∈ S, (d.block p:ℤ)^6) ∣ (d.minor S f).det := by
  classical
  have oddDvd : (∏ p ∈ S, (d.block p:ℤ)^6) ∣ (d.minor S f).det := by
    apply Finset.prod_dvd_of_coprime
    · intro p hp r hr ne
      change IsCoprime ((d.block p:ℤ)^6) ((d.block r:ℤ)^6)
      simp only [block,Nat.cast_pow,← pow_mul]
      apply IsCoprime.pow
      rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_natCast_natCast]
      exact (Nat.coprime_primes (d.odd_primes p (sub hp)).2 (d.odd_primes r (sub hr)).2).mpr ne
    · intro p hp
      exact d.minor_prime_power_dvd sub f ⟨p,hp⟩
  have sep : IsCoprime ((2:ℤ)^(K-12)) (∏ p ∈ S, (d.block p:ℤ)^6) := by
    apply IsCoprime.prod_right
    intro p hp
    simp only [block,Nat.cast_pow,← pow_mul]
    apply IsCoprime.pow
    rw [Int.isCoprime_iff_gcd_eq_one, show (2:ℤ)=(2:ℕ) from rfl, Int.gcd_natCast_natCast]
    exact (Nat.coprime_primes Nat.prime_two (d.odd_primes p (sub hp)).2).mpr
      (by have := (d.odd_primes p (sub hp)).1; omega)
  exact sep.mul_dvd (d.minor_two_power_dvd hk hc f) oddDvd

/-- The lower bound in MinorEstimates follows from the integral divisor. -/
theorem minor_divisibility_lower (hk : 249 ≤ K) {S : Finset ℕ} (sub : S ⊆ d.oddFactors)
    (hc : S.card = K-11) (f : Index S → Fin K) (nz : (d.minor S f).det ≠ 0) :
    divisibilityBound K S ≤ Real.log |((d.minor S f).det : ℝ)| := by
  classical
  let D := (d.minor S f).det
  have weaken : (∏ p ∈ S, (p:ℤ)^6) ∣ ∏ p ∈ S, (d.block p:ℤ)^6 := by
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    have hm := d.odd_mem_factors (sub hp)
    have pr := (d.odd_primes p (sub hp)).2
    have he := pr.factorization_pos_of_dvd d.positive.ne' (Nat.dvd_of_mem_primeFactors hm)
    have hb : (p:ℤ) ∣ (d.block p:ℤ) := by
      rw [block,Nat.cast_pow]
      exact dvd_pow_self _ he.ne'
    exact pow_dvd_pow_of_dvd hb 6
  have hD := (mul_dvd_mul_left ((2:ℤ)^(K-12)) weaken).trans (d.minor_full_factor_dvd hk sub hc f)
  rw [Finset.prod_pow,← Nat.cast_prod] at hD
  have absD : (2:ℤ)^(K-12)*(↑(∏ p ∈ S,p):ℤ)^6 ∣ |D| := by
    rw [← Int.natCast_natAbs, Int.dvd_natAbs]
    exact hD
  have le := Int.le_of_dvd (abs_pos.mpr nz) absD
  have real : (2:ℝ)^(K-12)*(↑(∏ p ∈ S,p):ℝ)^6 ≤ |(D:ℝ)| := by exact_mod_cast le
  have Ppos : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (d.odd_primes p (sub hp)).2.pos
  have h := log_le_log (by positivity) real
  rw [log_mul (by positivity) (by positivity),log_pow,log_pow,
    Nat.cast_sub (show 12 ≤ K by omega),Nat.cast_ofNat] at h
  norm_num only [Nat.cast_ofNat] at h
  unfold divisibilityBound
  rw [add_comm]
  exact h

end StrongRudin.RootData
