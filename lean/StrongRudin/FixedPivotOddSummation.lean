import StrongRudin.FixedPivot
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

namespace StrongRudin.FixedPivot.OddSum
open Real Finset
noncomputable section

/-- The arithmetic half of the weighted sum of local normalized orders. -/
def factorLogOn (S : Finset ℕ) (m : ℕ) : ℝ :=
  ∑ p ∈ S, (m.factorization p:ℝ)*log (p:ℝ)

private theorem factorLog_full {m : ℕ} (hm : 0 < m) :
    factorLogOn m.primeFactors m = log (m:ℝ) := by
  have prod : (m:ℝ) = ∏ p ∈ m.primeFactors, (p:ℝ)^(m.factorization p) := by
    exact_mod_cast Nat.prod_primeFactors_pow_factorization hm.ne'
  unfold factorLogOn
  calc
    (∑ p ∈ m.primeFactors, (m.factorization p:ℝ)*log (p:ℝ)) =
        ∑ p ∈ m.primeFactors, log ((p:ℝ)^(m.factorization p)) := by
      exact Finset.sum_congr rfl fun p _ => (log_pow _ _).symm
    _ = log (∏ p ∈ m.primeFactors, (p:ℝ)^(m.factorization p)) :=
      (log_prod (fun p hp => pow_ne_zero _
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero))).symm
    _ = log (m:ℝ) := congrArg log prod.symm

private theorem factorLog_support {m : ℕ} {S : Finset ℕ} (cover : m.primeFactors ⊆ S) :
    factorLogOn S m = factorLogOn m.primeFactors m := by
  symm
  apply Finset.sum_subset cover
  intro p _ notMem
  have hp : m.factorization p = 0 := by
    apply Finsupp.notMem_support_iff.mp
    rwa [Nat.support_factorization]
  simp [hp]

private theorem factorization_oddComplement (m : ℕ) :
    (oddComplement m).factorization = m.factorization.erase 2 :=
  Nat.factorization_ordCompl m 2

private theorem primeFactors_oddComplement (m : ℕ) :
    (oddComplement m).primeFactors = m.primeFactors.erase 2 := by
  rw [← Nat.support_factorization, factorization_oddComplement, Finsupp.support_erase,
    Nat.support_factorization]

/-- Every odd-place order enters once, including all odd factors of m;
the dyadic factor is removed exactly, not estimated. -/
theorem factorLog_oddComplement {m : ℕ} {S : Finset ℕ} (hm : 0 < m)
    (odd : ∀ p ∈ S, p ≠ 2) (cover : m.primeFactors.erase 2 ⊆ S) :
    factorLogOn S m = log (oddComplement m : ℝ) := by
  have hp : 0 < oddComplement m := Nat.ordCompl_pos 2 hm.ne'
  have sub : (oddComplement m).primeFactors ⊆ S := by
    rwa [primeFactors_oddComplement]
  calc
    factorLogOn S m = factorLogOn S (oddComplement m) := by
      apply Finset.sum_congr rfl
      intro p mem
      have fac : (oddComplement m).factorization p = m.factorization p := by
        rw [factorization_oddComplement, Finsupp.erase_ne (odd p mem)]
      rw [fac]
    _ = factorLogOn (oddComplement m).primeFactors (oddComplement m) := factorLog_support sub
    _ = log (oddComplement m : ℝ) := factorLog_full hp

private theorem oddComplement_log_le {m : ℕ} (hm : 0 < m) :
    log (oddComplement m:ℝ) ≤ log (m:ℝ) :=
  log_le_log (by exact_mod_cast Nat.ordCompl_pos 2 hm.ne')
    (by exact_mod_cast Nat.ordCompl_le m 2)

/-- The four actual positive offsets from the largest positioned hit. -/
def pivotDistance (n : Fin 5 → ℕ) (i : Fin 4) : ℕ := n 4 - n i.castSucc

def pivotVP (n : Fin 5 → ℕ) (p : ℕ) : ℕ :=
  ∑ i : Fin 4, (pivotDistance n i).factorization p

private theorem pivotDistance_pos {n : Fin 5 → ℕ} (hn : StrictMono n) (i : Fin 4) :
    0 < pivotDistance n i := by
  exact Nat.sub_pos_of_lt (hn (Fin.castSucc_lt_last i))

private theorem pivotLog_eq_sum {n : Fin 5 → ℕ} (hn : StrictMono n) :
    pivotLog (fun i => (n i:ℝ)) = ∑ i : Fin 4, log (pivotDistance n i:ℝ) := by
  have h (i : Fin 4) : (pivotDistance n i:ℝ) = (n 4:ℝ)-n i.castSucc := by
    exact Nat.cast_sub (hn.monotone (Fin.castSucc_lt_last i).le)
  rw [Fin.sum_univ_four]
  simp only [h,pivotLog]
  rfl

private theorem windowProduct_positive {n : Fin 5 → ℕ} (hn : StrictMono n) :
    0 < windowProductNat n := by
  let f (i j : Fin 5) : ℕ := (((n i:ℤ)-(n j:ℤ)).natAbs)
  have nz (i j : Fin 5) (lt : i < j) : 0 < f i j := by
    apply Int.natAbs_pos.mpr
    exact (sub_ne_zero.mpr (by exact_mod_cast (hn lt).ne))
  change 0 < f 0 1 * f 0 2 * f 0 3 * f 0 4 * f 1 2 * f 1 3 * f 1 4 * f 2 3 * f 2 4 * f 3 4
  repeat' first | apply Nat.mul_pos | (apply nz; decide)

end
end StrongRudin.FixedPivot.OddSum
namespace StrongRudin.FixedPivot.OddSum
open Real Finset
noncomputable section

private theorem not_two_of_coprime_square {q a : ℤ} {j b : ℕ}
    (cp : IsCoprime a q) (div : (8:ℤ) ∣ q)
    (root : (b:ℤ)^2 = q*(j:ℤ)+a) : ¬ (2:ℕ) ∣ b := by
  intro even
  have b2 : (2:ℤ) ∣ (b:ℤ) := by exact_mod_cast even
  have q2 : (2:ℤ) ∣ q := (by decide : (2:ℤ) ∣ 8).trans div
  have sq : (2:ℤ) ∣ (b:ℤ)^2 := b2.trans (dvd_pow_self _ (by decide : (2:ℕ) ≠ 0))
  have a2 := dvd_sub sq (dvd_mul_of_dvd_left q2 (j:ℤ))
  rw [root,add_sub_cancel_left] at a2
  obtain ⟨x,y,h⟩ := cp
  have bad : (2:ℤ) ∣ (1:ℤ) := by
    rw [← h]
    exact dvd_add (dvd_mul_of_dvd_right a2 x) (dvd_mul_of_dvd_right q2 y)
  exact (by decide : ¬ (2:ℤ) ∣ (1:ℤ)) bad

private theorem rootLog_eq {q a : ℤ} {j b : ℕ}
    (root : (b:ℤ)^2 = q*(j:ℤ)+a) :
    progressionLogRoot q a j = log (b:ℝ) := by
  have eq : (b:ℝ)^2 = (q:ℝ)*(j:ℝ)+(a:ℝ) := by exact_mod_cast root
  unfold progressionLogRoot
  rw [add_comm,← eq,log_pow]
  ring

private theorem log_root_odd_sum {q a : ℤ} {j b : ℕ} (bpos : 0 < b)
    (cp : IsCoprime a q) (div : (8:ℤ) ∣ q) (root : (b:ℤ)^2 = q*(j:ℤ)+a)
    {S : Finset ℕ} (cover : b.primeFactors.erase 2 ⊆ S) :
    factorLogOn S b = progressionLogRoot q a j := by
  have h2 : 2 ∉ b.primeFactors := fun h =>
    not_two_of_coprime_square cp div root (Nat.dvd_of_mem_primeFactors h)
  rw [Finset.erase_eq_of_notMem h2] at cover
  rw [factorLog_support cover,factorLog_full bpos,rootLog_eq root]

private theorem sum_pivotVP {n : Fin 5 → ℕ} (hn : StrictMono n) {S : Finset ℕ}
    (odd : ∀ p ∈ S, p ≠ 2)
    (cover : ∀ i : Fin 4, (pivotDistance n i).primeFactors.erase 2 ⊆ S) :
    (∑ p ∈ S, (pivotVP n p:ℝ)*log (p:ℝ)) =
      ∑ i : Fin 4, log (oddComplement (pivotDistance n i):ℝ) := by
  unfold pivotVP
  simp only [Nat.cast_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ =>
    factorLog_oddComplement (pivotDistance_pos hn i) odd (cover i)

private theorem pivotLog_odd_le {n : Fin 5 → ℕ} (hn : StrictMono n) :
    (∑ i : Fin 4, log (oddComplement (pivotDistance n i):ℝ)) ≤
      pivotLog (fun i => (n i:ℝ)) := by
  rw [pivotLog_eq_sum hn]
  exact Finset.sum_le_sum fun i _ => oddComplement_log_le (pivotDistance_pos hn i)

/-- Smallest obvious finite support from the arithmetic data. A larger
odd prime set may be used, for example to account for the actual payoff
construction's support. -/
def arithmeticSupport (b : ℕ) (n : Fin 5 → ℕ) : Finset ℕ :=
  (b.primeFactors ∪ (windowProductNat n).primeFactors ∪
    (Finset.univ : Finset (Fin 4)).biUnion (fun i => (pivotDistance n i).primeFactors)).erase 2

theorem arithmeticSupport_places (b : ℕ) (n : Fin 5 → ℕ) :
    ∀ p ∈ arithmeticSupport b n, Nat.Prime p ∧ p ≠ 2 := by
  intro p hp
  have h := Finset.mem_erase.mp hp
  refine ⟨?_,h.1⟩
  rcases Finset.mem_union.mp h.2 with base|piv
  · rcases Finset.mem_union.mp base with bpart|vpart
    · exact Nat.prime_of_mem_primeFactors bpart
    · exact Nat.prime_of_mem_primeFactors vpart
  · obtain ⟨i,_,m⟩ := Finset.mem_biUnion.mp piv
    exact Nat.prime_of_mem_primeFactors m

theorem arithmeticSupport_covers (b : ℕ) (n : Fin 5 → ℕ) :
    b.primeFactors.erase 2 ⊆ arithmeticSupport b n ∧
    (windowProductNat n).primeFactors.erase 2 ⊆ arithmeticSupport b n ∧
    (∀ i : Fin 4, (pivotDistance n i).primeFactors.erase 2 ⊆ arithmeticSupport b n) := by
  refine ⟨?_,?_,?_⟩
  · intro p hp
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
    exact Finset.mem_erase.mpr ⟨ne,Finset.mem_union_left _ (Finset.mem_union_left _ mem)⟩
  · intro p hp
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
    exact Finset.mem_erase.mpr ⟨ne,Finset.mem_union_left _ (Finset.mem_union_right _ mem)⟩
  · intro i p hp
    obtain ⟨ne,mem⟩ := Finset.mem_erase.mp hp
    exact Finset.mem_erase.mpr ⟨ne,Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨i,Finset.mem_univ _,mem⟩)⟩

/-- The three local inequalities required by the summation are stated on
one common normalized payoff. All numbers are in units of log p. -/
theorem pointwise_payoff_lower {u l r w loss payoff : ℝ}
    (hw : (3/2)*(u-r/2) ≤ w) (hc : loss ≤ 3*l/8+r/8)
    (hp : 0.014*w-loss ≤ payoff) :
    0.021*(u-r/2)-3*l/8-r/8 ≤ payoff := by
  linarith only [hw,hc,hp]

private theorem sum_weighted_lower (S : Finset ℕ) (lp u l r g : ℕ → ℝ)
    (logs : ∀ p ∈ S, 0 ≤ lp p)
    (bound : ∀ p ∈ S, 0.021*(u p-r p/2)-3*l p/8-r p/8 ≤ g p) :
    0.021*((∑ p ∈ S, u p*lp p)-(∑ p ∈ S, r p*lp p)/2) -
      3*(∑ p ∈ S, l p*lp p)/8 - (∑ p ∈ S, r p*lp p)/8 ≤
      ∑ p ∈ S, g p*lp p := by
  have weighted := Finset.sum_le_sum (s := S) fun p hp =>
    mul_le_mul_of_nonneg_right (bound p hp) (logs p hp)
  have ho :
      (∑ p ∈ S, (0.021*(u p-r p/2)-3*l p/8-r p/8)*lp p) =
      0.021*((∑ p ∈ S, u p*lp p)-(∑ p ∈ S, r p*lp p)/2) -
      3*(∑ p ∈ S, l p*lp p)/8 - (∑ p ∈ S, r p*lp p)/8 := by
    conv_lhs =>
      arg 2
      ext p
      rw [show (0.021*(u p-r p/2)-3*l p/8-r p/8)*lp p =
        0.021*((u p*lp p)-(r p*lp p)/2)-3*(l p*lp p)/8-(r p*lp p)/8 by ring]
    simp only [div_eq_mul_inv,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul]
  rwa [ho] at weighted

/-- S is any finite set of odd primes containing the three arithmetic
supports. G is explicitly the same normalized local payoff summed with
log p weights. This proves only the odd conjunct of FixedPivot.Estimates. -/
theorem odd_of_local_prime_bounds {q a : ℤ} {n : Fin 5 → ℕ} {b : ℕ}
    (bpos : 0 < b) (cp : IsCoprime a q) (div : (8:ℤ) ∣ q)
    (root : (b:ℤ)^2 = q*(n 4:ℤ)+a) (hn : StrictMono n) {S : Finset ℕ}
    (places : ∀ p ∈ S, Nat.Prime p ∧ p ≠ 2)
    (cover_b : b.primeFactors.erase 2 ⊆ S)
    (cover_V : (windowProductNat n).primeFactors.erase 2 ⊆ S)
    (cover_D : ∀ i : Fin 4, (pivotDistance n i).primeFactors.erase 2 ⊆ S)
    (width loss payoff : ℕ → ℝ) (G : ℝ)
    (payoffSum : G = ∑ p ∈ S, payoff p*log (p:ℝ))
    (localWidth : ∀ p ∈ S, (3/2)*((b.factorization p:ℝ)-(pivotVP n p:ℝ)/2) ≤ width p)
    (localLoss : ∀ p ∈ S, loss p ≤
      3*((windowProductNat n).factorization p:ℝ)/8+(pivotVP n p:ℝ)/8)
    (localPayoff : ∀ p ∈ S, 0.014*width p-loss p ≤ payoff p) :
    0.021*(progressionLogRoot q a (n 4)-pivotLog (fun i => (n i:ℝ))/2) -
      3*log (oddComplement (windowProductNat n):ℝ)/8 -
      pivotLog (fun i => (n i:ℝ))/8 ≤ G := by
  have odd (p) (hp : p ∈ S) := (places p hp).2
  have Mp := log_root_odd_sum bpos cp div root cover_b
  have Op := factorLog_oddComplement (windowProduct_positive hn) odd cover_V
  have Rp := sum_pivotVP hn odd cover_D
  have Rle := pivotLog_odd_le hn
  have bound := sum_weighted_lower S (fun p => log (p:ℝ)) (fun p => (b.factorization p:ℝ))
    (fun p => ((windowProductNat n).factorization p:ℝ)) (fun p => (pivotVP n p:ℝ)) payoff
    (fun p hp => log_nonneg (by exact_mod_cast (show 1 ≤ p from (places p hp).1.one_lt.le)))
    (fun p hp => pointwise_payoff_lower (localWidth p hp) (localLoss p hp) (localPayoff p hp))
  change 0.021*(factorLogOn S b-(∑ p ∈ S, (pivotVP n p:ℝ)*log (p:ℝ))/2) -
      3*factorLogOn S (windowProductNat n)/8 - (∑ p ∈ S, (pivotVP n p:ℝ)*log (p:ℝ))/8 ≤
      ∑ p ∈ S, payoff p*log (p:ℝ) at bound
  rw [Mp,Op,Rp,← payoffSum] at bound
  linarith only [bound,Rle]

end
end StrongRudin.FixedPivot.OddSum

#print axioms StrongRudin.FixedPivot.OddSum.factorLog_oddComplement
#print axioms StrongRudin.FixedPivot.OddSum.arithmeticSupport_covers
#print axioms StrongRudin.FixedPivot.OddSum.pointwise_payoff_lower
#print axioms StrongRudin.FixedPivot.OddSum.odd_of_local_prime_bounds
