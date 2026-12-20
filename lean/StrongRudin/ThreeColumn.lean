import StrongRudin.SignGram
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import StrongRudin.MinorReduction
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import StrongRudin.MinorEstimates
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

namespace StrongRudin.RootData
variable {K : ℕ} {q a : ℤ} (d : RootData K q a)

/-- In any selected block of hits, more than `2^c * (r-1)` hits give an
exactly `r`-element subfamily agreeing in all `c` specified columns. -/
theorem aligned_subset {c r : ℕ} (p : Fin c → ℕ) (B : Finset (Fin K))
    (large : 2 ^ c * (r - 1) < B.card) :
    ∃ S ⊆ B, S.card = r ∧ ∀ i ∈ S, ∀ j ∈ S, ∀ u, d.sign (p u) i = d.sign (p u) j := by
  classical
  let color (i : Fin K) (u : Fin c) : Bool := decide (d.sign (p u) i = 1)
  have hc : (Finset.univ : Finset (Fin c → Bool)).card = 2 ^ c := by simp
  obtain ⟨col, _, hcol⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := B) (t := (Finset.univ : Finset (Fin c → Bool))) (f := color)
    (fun i _ => Finset.mem_univ _) (n := r - 1) (by rwa [hc])
  obtain ⟨S,hS,card⟩ := Finset.exists_subset_card_eq (show r ≤ (B.filter (fun i => color i = col)).card by omega)
  refine ⟨S, fun i hi => (Finset.mem_filter.mp (hS hi)).1,card,?_⟩
  intro i hi j hj u
  have h := congrFun (((Finset.mem_filter.mp (hS hi)).2).trans ((Finset.mem_filter.mp (hS hj)).2).symm) u
  change decide (d.sign (p u) i = 1) = decide (d.sign (p u) j = 1) at h
  rcases d.sign_cases (p u) i with e|e <;> rcases d.sign_cases (p u) j with f|f <;> simp_all

/-- Applied to the last 8s−7 hits as in §4, independently of the
choice of the three columns (in particular for the heaviest three). -/
theorem last_three_aligned {s : ℕ} (hs : 1 ≤ s) (hk : 8 * (s-1) < K) (p : Fin 3 → ℕ) :
    ∃ S : Finset (Fin K), S.card = s ∧ (∀ i ∈ S, K - (8*s-7) ≤ i.val) ∧
      ∀ i ∈ S, ∀ j ∈ S, ∀ u, d.sign (p u) i = d.sign (p u) j := by
  let n := 8*s-7
  have hN : n ≤ K := by dsimp [n]; omega
  let e : Fin n ↪ Fin K := ⟨fun i => ⟨K-n+i.val, by have := i.isLt; omega⟩,
    fun i j h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
  let B := Finset.univ.map e
  have hB : B.card = n := by simp [B]
  have hb : 2^3*(s-1) < B.card := by rw [hB]; dsimp [n]; omega
  obtain ⟨S,sub,card,agree⟩ := d.aligned_subset p B hb
  refine ⟨S,card,?_,agree⟩
  intro i hi
  obtain ⟨j,_,rfl⟩ := Finset.mem_map.mp (sub hi)
  change K-n ≤ K-n+j.val
  omega
end StrongRudin.RootData
namespace StrongRudin.RootData
variable {K : ℕ} {q a : ℤ} (d : RootData K q a)

/-- Distinct positive square roots are ordered by their hit indices. -/
theorem x_strictMono : StrictMono d.x := by
  intro i j hij
  have hn : (d.n i : ℤ) < d.n j := by exact_mod_cast d.inc hij
  have hq : 0 < q := by rw [d.step]; have := d.positive; positivity
  have hsq : d.x i ^ 2 < d.x j ^ 2 := by
    rw [d.hit i,d.hit j]; linarith [mul_lt_mul_of_pos_left hn hq]
  exact lt_of_not_ge fun h => hsq.not_ge (pow_le_pow_left₀ (d.pos j).le h 2)

/-- Two hits agreeing at every prime have root difference divisible by 2Q. -/
theorem all_agree_dvd {i j : Fin K}
    (h : ∀ p ∈ d.Q.primeFactors, d.sign p i = d.sign p j) :
    (2*(d.Q : ℤ)) ∣ d.x i - d.x j := by
  have a1 : d.Q.primeFactors.filter (fun p => d.sign p i = d.sign p j) = d.Q.primeFactors :=
    Finset.filter_eq_self.mpr h
  simpa only [a1, d.block_prod] using d.same_dvd i j

/-- Integer span lower bound for an aligned class of m+1 hits. -/
theorem aligned_root_span {S : Finset (Fin K)} {m : ℕ} (hc : S.card = m+1)
    (h : ∀ i ∈ S, ∀ j ∈ S, ∀ p ∈ d.Q.primeFactors, d.sign p i = d.sign p j) :
    ∃ i j : Fin K, i ≤ j ∧ (2*(d.Q:ℤ))*(m:ℤ) ≤ d.x j - d.x i := by
  let f := S.orderEmbOfFin hc
  let z : Fin (m+1) := 0
  have inc : ∀ (k : ℕ) (hk : k < m+1),
      (2*(d.Q:ℤ))*(k:ℤ) ≤ d.x (f ⟨k,hk⟩) - d.x (f z) := by
    intro k
    induction k with
    | zero => intro _; simp [z]
    | succ k ih =>
      intro hk
      have hk' : k < m+1 := by omega
      let u : Fin (m+1) := ⟨k,hk'⟩
      let v : Fin (m+1) := ⟨k+1,hk⟩
      have uv : u < v := by exact Nat.lt_succ_self _
      have pos : 0 < d.x (f v) - d.x (f u) := sub_pos.mpr (d.x_strictMono (f.strictMono uv))
      have dvd := d.all_agree_dvd (i:=f v) (j:=f u) (h _ (S.orderEmbOfFin_mem hc v) _ (S.orderEmbOfFin_mem hc u))
      have gap := Int.le_of_dvd pos dvd
      have prev := ih hk'
      change 2*(d.Q:ℤ)*(k:ℤ) ≤ d.x (f u) - d.x (f z) at prev
      change 2*(d.Q:ℤ)*(↑(k+1):ℤ) ≤ d.x (f v) - d.x (f z)
      push_cast
      linarith
  let e : Fin (m+1) := ⟨m,by omega⟩
  exact ⟨f z, f e, f.monotone (Fin.zero_le _), inc m e.isLt⟩

/-- Entire-data span, using the index bound in RootData; no square roots
or rounding appear in the final inequality. -/
theorem root_span_square {i j : Fin K} (ij : i ≤ j) :
    8*(d.x j-d.x i)^2 ≤ 3*(K:ℤ)^2*q := by
  have hq : 0 ≤ q := by rw [d.step]; positivity
  have hI : 0 ≤ (d.n i:ℤ) := Int.natCast_nonneg _
  have hJ : (8:ℤ)*(d.n j:ℤ) ≤ 3*(K:ℤ)^2 := by exact_mod_cast d.bound j
  have sq : (d.x j-d.x i)^2 ≤ d.x j^2 - d.x i^2 := by
    have z := mul_nonneg (d.pos i).le (sub_nonneg.mpr (d.x_strictMono.monotone ij))
    nlinarith
  rw [d.hit j,d.hit i] at sq
  nlinarith [mul_le_mul_of_nonneg_right hJ hq, mul_nonneg hq hI]

theorem all_sign_packing (hK : 0 < K) :
    8*d.Q*((K-1)/2^d.Q.primeFactors.card)^2 ≤ 3*K^2 := by
  classical
  let c := d.Q.primeFactors.card
  let p := d.Q.primeFactors.orderEmbOfFin (show d.Q.primeFactors.card = c from rfl)
  let C := 2^c
  let m := (K-1)/C
  have hC : 0 < C := by dsimp [C]; positivity
  have hcount : 2^c*((m+1)-1) < (Finset.univ : Finset (Fin K)).card := by
    simp only [Nat.add_sub_cancel, Finset.card_univ, Fintype.card_fin]
    change C*((K-1)/C) < K
    have z := Nat.div_mul_le_self (K-1) C
    rw [Nat.mul_comm] at z
    omega
  obtain ⟨S,_,hc,agree⟩ := d.aligned_subset p Finset.univ hcount
  have hh : ∀ i ∈ S, ∀ j ∈ S, ∀ v ∈ d.Q.primeFactors, d.sign v i = d.sign v j := by
    intro i hi j hj v hv
    obtain ⟨u,hu⟩ : v ∈ Set.range p := by rw [Finset.range_orderEmbOfFin]; exact hv
    exact hu ▸ agree i hi j hj u
  obtain ⟨i,j,ij,span⟩ := d.aligned_root_span hc hh
  have sq := pow_le_pow_left₀ (show 0 ≤ (2*(d.Q:ℤ))*(m:ℤ) by positivity) span 2
  have upper := d.root_span_square ij
  have hu : 8*(d.x j-d.x i)^2 ≤ 3*(K:ℤ)^2*(4*(d.Q:ℤ)) := upper.trans_eq (congrArg (fun v : ℤ => 3*(K:ℤ)^2*v) d.step)
  have hq : (0:ℤ) < d.Q := by exact_mod_cast d.positive
  change 8*d.Q*m^2 ≤ 3*K^2
  suffices goal : (8:ℤ)*(d.Q:ℤ)*(m:ℤ)^2 ≤ 3*(K:ℤ)^2 by exact_mod_cast goal
  apply le_of_mul_le_mul_right (a := (4*(d.Q:ℤ))) _ (by positivity)
  nlinarith

end StrongRudin.RootData
namespace StrongRudin.RootData
variable {K : ℕ} {q a : ℤ} (d : RootData K q a)
/-- Denominator-cleared form of §4's first displayed three-column inequality. -/
theorem all_sign_scalar {C : ℕ} (hC : C = 2^d.Q.primeFactors.card) (hK : 0 < K) :
    8*d.Q*(K-C)^2 ≤ 3*K^2*C^2 := by
  have hp := d.all_sign_packing hK
  rw [← hC] at hp
  let m := (K-1)/C
  have hc : 0 < C := by rw [hC]; positivity
  have z := Nat.mod_add_div (K-1) C
  have small := Nat.mod_lt (K-1) hc
  have lower : K-C ≤ C*m := by dsimp [m]; omega
  calc
    8*d.Q*(K-C)^2 ≤ 8*d.Q*(C*m)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left lower 2)
    _ = (8*d.Q*m^2)*C^2 := by ring
    _ ≤ 3*K^2*C^2 := Nat.mul_le_mul_right _ hp

/-- Uniform finite threshold at K≥249, without dividing any roots. -/
theorem all_sign_cap {C : ℕ} (hC : C = 2^d.Q.primeFactors.card)
    (hc : C ≤ 249) (hK : 249 ≤ K) :
    8*d.Q*(249-C)^2 ≤ 3*249^2*C^2 := by
  have hs := d.all_sign_scalar hC (by omega)
  have hCK : C ≤ K := hc.trans hK
  have le : (249-C)*K ≤ 249*(K-C) := by
    have e := Nat.mul_le_mul_left C hK
    obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hc
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hCK
    rw [hu,hv] at e ⊢
    simp only [Nat.add_sub_cancel_left] at *
    nlinarith
  have cmp := Nat.pow_le_pow_left le 2
  have hp : 8*d.Q*(249-C)^2*K^2 ≤ (3*249^2*C^2)*K^2 := calc
    _ = 8*d.Q*((249-C)*K)^2 := by ring
    _ ≤ 8*d.Q*(249*(K-C))^2 := Nat.mul_le_mul_left _ cmp
    _ = (8*d.Q*(K-C)^2)*249^2 := by ring
    _ ≤ (3*K^2*C^2)*249^2 := Nat.mul_le_mul_right _ hs
    _ = _ := by ring
  exact Nat.le_of_mul_le_mul_right hp (by positivity : 0 < K^2)

theorem min_odd_product {k : ℕ} (hlen : (sieve k).length + 1 = d.Q.primeFactors.card) :
    2*(sieve k).prod ≤ d.Q := by
  let P := d.Q.primeFactors.erase 2
  have ps : OddPrimes P := by
    intro p hp
    obtain ⟨hne,hin⟩ := Finset.mem_erase.mp hp
    have prime := Nat.prime_of_mem_primeFactors hin
    exact ⟨lt_of_le_of_ne prime.two_le hne.symm,prime⟩
  have card := Finset.card_erase_add_one d.two_mem
  have lo := Nat.mul_le_mul_left 2 (sieve_product ps (k:=k) (by dsimp [P]; omega))
  have hi := Nat.le_of_dvd d.positive (Nat.prod_primeFactors_dvd d.Q)
  rw [← Finset.mul_prod_erase _ _ d.two_mem] at hi
  exact lo.trans hi

end StrongRudin.RootData
namespace StrongRudin.RootData
variable {K : ℕ} {q a : ℤ} (d : RootData K q a)
/-- First regime of the three-column theorem: none of the seven small
prime-factor counts can occur for an actual minimal counterexample. -/
theorem eight_le_primeFactors {N : ℕ} (short : Short N K q a) (hk : 249 ≤ K) :
    8 ≤ d.Q.primeFactors.card := by
  by_contra! hlt
  have spos : 0 < d.Q.primeFactors.card := Finset.card_pos.mpr ⟨2,d.two_mem⟩
  have ne6 : d.Q ≠ 6 := by
    intro e
    apply short.ne24
    simpa [e] using d.step
  have cases : d.Q.primeFactors.card = 1 ∨ d.Q.primeFactors.card = 2 ∨
      d.Q.primeFactors.card = 3 ∨ d.Q.primeFactors.card = 4 ∨
      d.Q.primeFactors.card = 5 ∨ d.Q.primeFactors.card = 6 ∨ d.Q.primeFactors.card = 7 := by omega
  rcases cases with h|h|h|h|h|h|h
  · have lo := d.min_odd_product (k:=3) (by rw [h]; decide)
    have low : 2 ≤ d.Q := (show 2 = 2*(sieve 3).prod by decide).le.trans lo
    have up := d.all_sign_cap (C:=2) (by rw [h]; decide) (by decide) hk
    norm_num at up
    omega
  · have lo := d.min_odd_product (k:=4) (by rw [h]; decide)
    have low : 6 ≤ d.Q := (show 6 = 2*(sieve 4).prod by decide).le.trans lo
    have up := d.all_sign_cap (C:=4) (by rw [h]; decide) (by decide) hk
    norm_num at up
    omega
  · have lo := d.min_odd_product (k:=6) (by rw [h]; decide)
    have low : 30 ≤ d.Q := (show 30 = 2*(sieve 6).prod by decide).le.trans lo
    have up := d.all_sign_cap (C:=8) (by rw [h]; decide) (by decide) hk
    norm_num at up
    omega
  · have lo := d.min_odd_product (k:=8) (by rw [h]; decide)
    have low : 210 ≤ d.Q := (show 210 = 2*(sieve 8).prod by decide).le.trans lo
    have up := d.all_sign_cap (C:=16) (by rw [h]; decide) (by decide) hk
    norm_num at up
    omega
  · have lo := d.min_odd_product (k:=12) (by rw [h]; decide)
    have low : 2310 ≤ d.Q := (show 2310 = 2*(sieve 12).prod by decide).le.trans lo
    have up := d.all_sign_cap (C:=32) (by rw [h]; decide) (by decide) hk
    norm_num at up
    omega
  · have lo := d.min_odd_product (k:=14) (by rw [h]; decide)
    have low : 30030 ≤ d.Q := (show 30030 = 2*(sieve 14).prod by decide).le.trans lo
    have up := d.all_sign_cap (C:=64) (by rw [h]; decide) (by decide) hk
    norm_num at up
    omega
  · have lo := d.min_odd_product (k:=18) (by rw [h]; decide)
    have low : 510510 ≤ d.Q := (show 510510 = 2*(sieve 18).prod by decide).le.trans lo
    have up := d.all_sign_cap (C:=128) (by rw [h]; decide) (by decide) hk
    norm_num at up
    omega
end StrongRudin.RootData

namespace StrongRudin.RootData
open Finset Real
variable {K : ℕ} {q a : ℤ} (d : RootData K q a)

/-- The quadratic sign budget is exactly the sum of Gram entries over a
subset of hits (including its diagonal). -/
theorem gram_sq_sum (S : Finset (Fin K)) :
    (∑ i ∈ S, ∑ j ∈ S, d.gram i j) =
      ∑ p ∈ d.Q.primeFactors, d.weight p * (∑ i ∈ S, d.column p i)^2 := by
  unfold gram
  calc
    _ = ∑ i ∈ S, ∑ p ∈ d.Q.primeFactors, ∑ j ∈ S, d.weight p * d.column p j * d.column p i := by
      apply sum_congr rfl; intro i _; exact sum_comm
    _ = ∑ p ∈ d.Q.primeFactors, ∑ i ∈ S, ∑ j ∈ S, d.weight p * d.column p j * d.column p i := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro p _
      simp only [← sum_mul, ← mul_sum, sq]
      ring

/-- In a set aligned on P, the columns in P alone account for the
cardinality squared times their total weight. -/
theorem aligned_weight_lower {S : Finset (Fin K)} {P : Finset ℕ}
    (hp : P ⊆ d.Q.primeFactors)
    (agree : ∀ i ∈ S, ∀ j ∈ S, ∀ p ∈ P, d.sign p i = d.sign p j) :
    (S.card:ℝ)^2*(∑ p ∈ P, d.weight p) ≤ ∑ i ∈ S, ∑ j ∈ S, d.gram i j := by
  rw [d.gram_sq_sum]
  by_cases ne : S.Nonempty
  · choose i hi using ne
    calc
      _ = ∑ p ∈ P, d.weight p * (∑ j ∈ S, d.column p j)^2 := by
        rw [mul_sum]
        apply sum_congr rfl
        intro p h
        have hh : (∑ j ∈ S, d.column p j) = (S.card:ℝ) * d.column p i := by
          calc
            _ = ∑ _j ∈ S, d.column p i := sum_congr rfl fun j hj => by
              unfold column; exact_mod_cast agree j hj i hi p h
            _ = _ := by simp
        rw [hh]
        unfold column
        rcases d.sign_cases p i with e|e <;> simp [e] <;> ring
      _ ≤ _ := by
        apply sum_le_sum_of_subset_of_nonneg hp
        intro p h _
        exact mul_nonneg (log_nonneg (by exact_mod_cast d.block_pos h : (1:ℝ) ≤ d.block p)) (sq_nonneg _)
  · simp [Finset.not_nonempty_iff_eq_empty.mp ne]

/-- The actual roots satisfy the subset log-distance budget, with the
diagonal removed explicitly and all remaining pairs ordered. -/
theorem aligned_pair_log_budget {S : Finset (Fin K)} {P : Finset ℕ}
    (hp : P ⊆ d.Q.primeFactors)
    (agree : ∀ i ∈ S, ∀ j ∈ S, ∀ p ∈ P, d.sign p i = d.sign p j) :
    (S.card:ℝ)^2*(∑ p ∈ P, d.weight p) ≤ (S.card:ℝ)*Real.log d.Q +
      2*(∑ i ∈ S, ∑ j ∈ S.erase i, Real.log (|(d.x i:ℝ)-d.x j|/Real.sqrt (q:ℝ))) := by
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S, d.gram i j := d.aligned_weight_lower hp agree
    _ ≤ ∑ i ∈ S, (Real.log d.Q +
         ∑ j ∈ S.erase i, 2*Real.log (|(d.x i:ℝ)-d.x j|/Real.sqrt (q:ℝ))) := by
      apply sum_le_sum
      intro i hi
      rw [← add_sum_erase S _ hi, d.gram_diag]
      exact add_le_add_right (sum_le_sum (fun j hj =>
        (d.pair_bounds ((Finset.ne_of_mem_erase hj).symm)).2)) _
    _ = _ := by simp only [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
end StrongRudin.RootData
namespace StrongRudin
open Finset
/-- Sum of ordered pair distances in a real interval: the factor one half
is sharp (two endpoint clusters of equal size). The direct chord proof
does not require sorting the points or expanding adjacent gaps. -/
theorem ordered_pair_span {ι : Type*} (S : Finset ι) (x : ι → ℝ) {a L : ℝ}
    (hL : 0 < L) (hlo : ∀ i ∈ S, a ≤ x i) (hhi : ∀ i ∈ S, x i ≤ a+L) :
    2*(∑ i ∈ S, ∑ j ∈ S, |x i-x j|) ≤ (S.card:ℝ)^2*L := by
  let u i := x i-a
  let U := ∑ i ∈ S, u i
  have lo : ∀ i ∈ S, 0 ≤ u i := fun i h => sub_nonneg.mpr (hlo i h)
  have hi : ∀ i ∈ S, u i ≤ L := by intro i h; dsimp [u]; linarith [hhi i h]
  have pair (i j : ι) (iS : i ∈ S) (jS : j ∈ S) :
      L*|x i-x j| ≤ L*u i + L*u j - 2*u i*u j := by
    rw [show x i-x j = u i-u j by dsimp [u]; ring]
    rcases le_total (u i) (u j) with e|e
    · rw [abs_of_nonpos (sub_nonpos.mpr e)]
      nlinarith [mul_nonneg (lo i iS) (sub_nonneg.mpr (hi j jS))]
    · rw [abs_of_nonneg (sub_nonneg.mpr e)]
      nlinarith [mul_nonneg (lo j jS) (sub_nonneg.mpr (hi i iS))]
  have matrix : L*(∑ i ∈ S, ∑ j ∈ S, |x i-x j|) ≤ 2*(S.card:ℝ)*L*U-2*U^2 := by
    calc
      _ = ∑ i ∈ S, ∑ j ∈ S, L*|x i-x j| := by simp only [mul_sum]
      _ ≤ ∑ i ∈ S, ∑ j ∈ S, (L*u i + L*u j - 2*u i*u j) :=
        sum_le_sum fun i iS => sum_le_sum fun j jS => pair i j iS jS
      _ = _ := by
        dsimp [U]; simp only [sum_sub_distrib, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, ← sum_mul]
        ring
  apply le_of_mul_le_mul_right (a := L) _ hL
  nlinarith [sq_nonneg ((S.card:ℝ)*L-2*U)]
end StrongRudin
namespace StrongRudin
open Finset Real
/-- AM–GM on exactly the ordered off-diagonal pairs, in additive log form. -/
theorem log_budget_of_span {ι : Type*} [DecidableEq ι] (S : Finset ι) (x : ι → ℝ)
    {a L G : ℝ} (hL : 0 < L) (hG : 0 < G) (hS : 2 ≤ S.card)
    (hlo : ∀ i ∈ S, a ≤ x i) (hhi : ∀ i ∈ S, x i ≤ a+L)
    (inj : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → x i ≠ x j)
    (cap : (S.card:ℝ)*L ≤ 2*((S.card:ℝ)-1)*G) :
    (∑ i ∈ S, ∑ j ∈ S.erase i, log |x i-x j|) ≤
      (S.card:ℝ)*((S.card:ℝ)-1)*log G := by
  let r : ℝ := S.card
  have hr : 0 ≤ r := by dsimp [r]; positivity
  have hc (i : ι) (hi : i ∈ S) : ((S.erase i).card:ℝ) = r-1 := by
    dsimp [r]; rw [card_erase_of_mem hi,Nat.cast_sub (by omega)]
    norm_num
  have sep (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S.erase i) : 0 < |x i-x j| :=
    abs_pos.mpr (sub_ne_zero.mpr (inj i hi j (mem_of_mem_erase hj) (ne_of_mem_erase hj).symm))
  have pair (i : ι) (hi : i ∈ S) (j : ι) (hj : j ∈ S.erase i) :
      log |x i-x j| ≤ |x i-x j|/G + (log G-1) := by
    have h := log_le_sub_one_of_pos (div_pos (sep i hi j hj) hG)
    rw [log_div (sep i hi j hj).ne' hG.ne'] at h
    linarith
  have e (i : ι) (hi : i ∈ S) :
      (∑ j ∈ S.erase i, |x i-x j|) = ∑ j ∈ S, |x i-x j| := by
    rw [← add_sum_erase S _ hi]; simp
  have means := ordered_pair_span S x hL hlo hhi
  have sdist : (∑ i ∈ S, ∑ j ∈ S.erase i, |x i-x j|) ≤ r*(r-1)*G := by
    rw [sum_congr rfl e]
    change 2*(∑ i ∈ S, ∑ j ∈ S, |x i-x j|) ≤ r^2*L at means
    change r*L ≤ 2*(r-1)*G at cap
    nlinarith [mul_le_mul_of_nonneg_left cap hr]
  calc
    _ ≤ ∑ i ∈ S, ∑ j ∈ S.erase i, (|x i-x j|/G + (log G-1)) :=
      sum_le_sum fun i hi => sum_le_sum fun j hj => pair i hi j hj
    _ = (∑ i ∈ S, ∑ j ∈ S.erase i, |x i-x j|)/G + r*(r-1)*(log G-1) := by
      have row (i : ι) (hi : i ∈ S) :
          (∑ j ∈ S.erase i, (|x i-x j|/G + (log G-1))) =
          (∑ j ∈ S.erase i, |x i-x j|)/G + (r-1)*(log G-1) := by
        simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul, sum_const, nsmul_eq_mul,hc i hi]
      rw [sum_congr rfl row]; simp only [sum_add_distrib, div_eq_mul_inv, ← sum_mul, sum_const, nsmul_eq_mul]
      rfl
    _ ≤ _ := by
      have u := (div_le_iff₀ hG).mpr sdist
      change _ ≤ r*(r-1)*log G
      linarith

namespace RootData
variable {K : ℕ} {q a : ℤ} (d : RootData K q a)
/-- §4 headline aligned sign budget directly for a root subset in a
normalized interval. The arguments are just membership, span and a bound
for the mean pair distance; there is no Gram or log assumption. -/
theorem three_aligned_span_budget {S : Finset (Fin K)} {P : Finset ℕ}
    (hp : P ⊆ d.Q.primeFactors)
    (agree : ∀ i ∈ S, ∀ j ∈ S, ∀ p ∈ P, d.sign p i = d.sign p j)
    {A L G : ℝ} (hL : 0 < L) (hG : 0 < G) (hS : 2 ≤ S.card)
    (hlo : ∀ i ∈ S, A ≤ (d.x i:ℝ)/sqrt q)
    (hhi : ∀ i ∈ S, (d.x i:ℝ)/sqrt q ≤ A+L)
    (cap : (S.card:ℝ)*L ≤ 2*((S.card:ℝ)-1)*G) :
    (S.card:ℝ)^2*(∑ p ∈ P, d.weight p) ≤ (S.card:ℝ)*log d.Q +
        2*((S.card:ℝ)*((S.card:ℝ)-1)*log G) := by
  have qp : (0:ℝ) < sqrt q := sqrt_pos.mpr d.step_pos
  have bound := log_budget_of_span S (fun i => (d.x i:ℝ)/sqrt q) hL hG hS hlo hhi
    (fun i _ j _ ne eq => d.roots_ne ne (by exact_mod_cast (div_left_inj' qp.ne').mp eq)) cap
  simp_rw [← sub_div, abs_div, abs_of_pos qp] at bound
  exact (d.aligned_pair_log_budget hp agree).trans (by linarith only [bound])
end RootData
end StrongRudin

namespace StrongRudin.Numeric

private theorem prime_large_residue {p : ℕ} (hp : p.Prime) (h : 3 < p) :
    p % 6 = 1 ∨ p % 6 = 5 := by
  have h2 := hp.eq_two_or_odd
  have h3 : p % 3 ≠ 0 := by
    intro hh
    have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero hh
    have he := (hp.dvd_iff_eq (by decide : 3 ≠ 1)).mp hd
    omega
  omega

/-- Zero-indexed, valid for any strictly increasing prefix of primes. -/
theorem ordered_prime_floor (p : ℕ → ℕ) (s : ℕ)
    (prime : ∀ i < s, (p i).Prime)
    (inc : ∀ i, i+1 < s → p i < p (i+1)) :
    ∀ i, 2 ≤ i → i < s → 3*i-2 ≤ p i := by
  have quot : ∀ i, 2 ≤ i → i < s → i-1 ≤ p i / 3 := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hlo hi
      by_cases hb : i = 1
      · subst i
        have a := (prime 0 (by omega)).two_le
        have b : p 0 < p 1 := inc 0 (by omega)
        have c : p 1 < p 2 := inc 1 hi
        change 1 ≤ p 2 / 3
        omega
      · have a := ih (by omega) (by omega)
        have b : 3 < p i := by
          by_cases h2 : i = 2
          · subst i
            have h0 := (prime 0 (by omega)).two_le
            have h1 : p 0 < p 1 := inc 0 (by omega)
            have h2 : p 1 < p 2 := inc 1 (by omega)
            omega
          · omega
        have c := inc i hi
        have r := prime_large_residue (prime i (by omega)) b
        have r' := prime_large_residue (prime (i+1) hi) (by omega)
        omega
  intro i hlo hi
  have a := quot i hlo hi
  have b : 3 < p i := by
    by_cases h : i = 2
    · subst i
      have h0 := (prime 0 (by omega)).two_le
      have h1 : p 0 < p 1 := inc 0 (by omega)
      have h2 : p 1 < p 2 := inc 1 hi
      omega
    · omega
  have c := prime_large_residue (prime i hi) b
  omega

theorem three_prime_power_product {p e : ℕ → ℕ} {s : ℕ}
    (hs : 8 ≤ s) (prime : ∀ i < s, (p i).Prime)
    (inc : ∀ i, i+1 < s → p i < p (i+1))
    (he : ∀ i < s, 1 ≤ e i) :
    (3*(s:ℝ)-9)^3 <
      (p (s-3):ℝ)^e (s-3) * (p (s-2):ℝ)^e (s-2) * (p (s-1):ℝ)^e (s-1) := by
  have hb (i : ℕ) (hi : 2 ≤ i) (his : i < s) :
      3*(i:ℝ)-2 ≤ (p i:ℝ)^e i := by
    have hp := ordered_prime_floor p s prime inc i hi his
    have ht : 3*i = (3*i-2)+2 := by omega
    have hr : (3:ℝ)*i = ((3*i-2:ℕ):ℝ)+2 := by exact_mod_cast ht
    have hb' : ((3*i-2:ℕ):ℝ) ≤ p i := by exact_mod_cast hp
    have hf : (1:ℝ) ≤ p i := by
      exact_mod_cast (show 1 ≤ p i from (prime i his).two_le.trans' (by decide))
    have ha := pow_le_pow_right₀ hf (he i his)
    simpa using (show 3*(i:ℝ)-2 ≤ (p i:ℝ)^e i by linarith)
  have a := hb (s-3) (by omega) (by omega)
  have b := hb (s-2) (by omega) (by omega)
  have c := hb (s-1) (by omega) (by omega)
  rw [Nat.cast_sub (by omega : 3≤s)] at a
  rw [Nat.cast_sub (by omega : 2≤s)] at b
  rw [Nat.cast_sub (by omega : 1≤s)] at c
  norm_num at a b c
  let z := 3*(s:ℝ)-9
  have hz : 15 ≤ z := by
    have sr : (8:ℝ) ≤ s := by exact_mod_cast hs
    dsimp [z]; linarith
  have aa : z-2 ≤ (p (s-3):ℝ)^e (s-3) := by dsimp [z]; linarith
  have bb : z+1 ≤ (p (s-2):ℝ)^e (s-2) := by dsimp [z]; linarith
  have cc : z+4 ≤ (p (s-1):ℝ)^e (s-1) := by dsimp [z]; linarith
  have ab := mul_le_mul aa bb (by linarith) (by positivity)
  have abc := mul_le_mul ab cc (by linarith) (by positivity)
  have hprod : z^3 < (z-2)*(z+1)*(z+4) := by
    nlinarith [sq_nonneg (z-15)]
  exact hprod.trans_le abc

theorem three_largest_weight_lower {p e : ℕ → ℕ} {s : ℕ} {P : ℝ}
    (hs : 8 ≤ s) (prime : ∀ i < s, (p i).Prime)
    (inc : ∀ i, i+1 < s → p i < p (i+1))
    (he : ∀ i < s, 1 ≤ e i)
    (largest : ∀ i j k : ℕ, i < j → j < k → k < s →
      Real.log ((p i:ℝ)^e i) + Real.log ((p j:ℝ)^e j) +
        Real.log ((p k:ℝ)^e k) ≤ P) :
    3 * Real.log (3*(s:ℝ)-9) < P := by
  have pr := three_prime_power_product hs prime inc he
  have hz : 0 < 3*(s:ℝ)-9 := by
    have h : (8:ℝ) ≤ s := by exact_mod_cast hs
    linarith
  have hpos (i : ℕ) (hi : i < s) : 0 < (p i:ℝ)^e i := by
    have h : (0:ℝ) < p i := by exact_mod_cast (prime i hi).pos
    positivity
  have l := Real.log_lt_log (pow_pos hz 3) pr
  rw [Real.log_pow, Real.log_mul (mul_ne_zero (hpos _ (by omega)).ne'
      (hpos _ (by omega)).ne') (hpos _ (by omega)).ne',
    Real.log_mul (hpos _ (by omega)).ne' (hpos _ (by omega)).ne'] at l
  exact l.trans_le (largest (s-3) (s-2) (s-1) (by omega) (by omega) (by omega))

theorem three_weight_to_gap {s P g : ℝ} (hs : 8 ≤ s)
    (hP : 3*Real.log (3*s-9) ≤ P)
    (hg : Real.exp (s*P/(3*(s-1))) ≤ g) :
    (3*s-9)*Real.exp (Real.log (3*s-9)/(s-1)) ≤ g := by
  have hp : 0 < s-1 := by linarith
  have hz : 0 < 3*s-9 := by linarith
  rw [← Real.exp_log hz, ← Real.exp_add]
  refine (Real.exp_le_exp.mpr ?_).trans hg
  have h₁ : Real.log (Real.exp (Real.log (3*s-9))) = Real.log (3*s-9) :=
    Real.log_exp _
  rw [h₁, ← Real.exp_log hz, Real.log_exp]
  have pos : 0 < 3*(s-1) := by linarith
  apply (le_div_iff₀ pos).2
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hP (show 0 ≤ s by linarith)]

end StrongRudin.Numeric

namespace StrongRudin.Numeric

/-- From the constants checked separately at s=8, obtain the final
incompatible bounds on the geometric mean used in Three columns. -/
theorem three_column_large_end {s g : ℝ} (hs : 8 ≤ s)
    (base : 40 < 15 * Real.log 15)
    (hg : (3*s-9) * Real.exp (Real.log (3*s-9) / (s-1)) ≤ g)
    (hup : g ≤ (5/2)*s) : False := by
  have hp : 0 < s-1 := by linarith
  have hz : 15 ≤ 3*s-9 := by linarith
  have hlog := Real.log_le_log (by norm_num : (0:ℝ)<15) hz
  have hlogp : 0 ≤ Real.log (3*s-9) := Real.log_nonneg (by linarith)
  have hcoef : (15/8:ℝ) ≤ (3*s-9)/(s-1) := by
    apply (le_div_iff₀ hp).2
    linarith
  have h1 : 5 < ((3*s-9)/(s-1))*Real.log (3*s-9) := by
    have h2 := mul_le_mul hcoef hlog (Real.log_nonneg (by norm_num)) (by positivity)
    linarith only [base, h2]
  have h2 := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (Real.log (3*s-9)/(s-1)))
    (show 0 ≤ 3*s-9 by linarith)
  have h3 : (3*s-9)*(Real.log (3*s-9)/(s-1)+1) =
      (3*s-9)+((3*s-9)/(s-1))*Real.log (3*s-9) := by ring
  linarith only [hg,hup,hs,h1,h2,h3]

end StrongRudin.Numeric
namespace StrongRudin
open Finset
/-- A fixed-cardinality maximal weight subset has at least the overall
average weight. This allows weight ties and orders neither the prime bases
nor the prime powers. -/
theorem exists_weight_maximal {α : Type*} (F : Finset α) (w : α → ℝ) {k : ℕ}
    (hk : k ≤ F.card) :
    ∃ P ⊆ F, P.card = k ∧
      (∀ A ⊆ F, A.card = k → (∑ i ∈ A, w i) ≤ ∑ i ∈ P, w i) ∧
      (k:ℝ)*(∑ i ∈ F, w i) ≤ (F.card:ℝ)*(∑ i ∈ P, w i) := by
  classical
  obtain ⟨B,hB,cB⟩ := Finset.exists_subset_card_eq hk
  obtain ⟨P,hP,maxP⟩ := (F.powersetCard k).exists_max_image
      (fun S : Finset α => ∑ i ∈ S, w i)
      ⟨B,mem_powersetCard.mpr ⟨hB,cB⟩⟩
  obtain ⟨sub, card⟩ := mem_powersetCard.mp hP
  have maxP' (A : Finset α) (hA : A ⊆ F) (a : A.card = k) :
      (∑ i ∈ A, w i) ≤ ∑ i ∈ P, w i := maxP _ (mem_powersetCard.mpr ⟨hA,a⟩)
  refine ⟨P,sub,card,maxP',?_⟩
  have cmp (a : α) (ha : a ∈ F \ P) (p : α) (hp : p ∈ P) : w a ≤ w p := by
    let A := insert a (P.erase p)
    obtain ⟨haF, haP⟩ := mem_sdiff.mp ha
    have haE : a ∉ P.erase p := fun h => haP (mem_of_mem_erase h)
    have subA : A ⊆ F := by
      intro b hb
      rcases mem_insert.mp hb with rfl|h
      · exact haF
      · exact sub (mem_of_mem_erase h)
    have cardA : A.card = k := by
      dsimp [A]
      rw [card_insert_of_notMem haE, card_erase_add_one hp, card]
    have bound := maxP' A subA cardA
    dsimp [A] at bound
    rw [sum_insert haE, ← add_sum_erase P w hp] at bound
    linarith
  have outside : (k:ℝ)*(∑ i ∈ F \ P, w i) ≤ ((F \ P).card:ℝ)*(∑ i ∈ P, w i) := by
    conv_lhs => rw [mul_sum]
    have forms := sum_le_sum (s := F \ P) (fun a ha =>
      sum_le_sum (s := P) (fun p hp => cmp a ha p hp))
    simpa only [sum_const, nsmul_eq_mul,card] using forms
  have c := Finset.card_sdiff_add_card_eq_card sub
  have cR : ((F \ P).card:ℝ) + (k:ℝ) = F.card := by exact_mod_cast (card ▸ c)
  have ad := sum_sdiff (f := w) sub
  calc
    _ = (k:ℝ)*(∑ p ∈ F \ P, w p)+(k:ℝ)*(∑ p ∈ P, w p) := by rw [← ad]; ring
    _ ≤ ((F \ P).card:ℝ)*(∑ i ∈ P, w i)+(k:ℝ)*(∑ p ∈ P, w p) :=
      add_le_add_left outside _
    _ = _ := by rw [← add_mul, cR]
end StrongRudin
#print axioms StrongRudin.exists_weight_maximal
namespace StrongRudin.RootData
open Finset Real
variable {K : ℕ} {q a : ℤ} (d : RootData K q a)
theorem heaviest_three (hs : 8 ≤ d.Q.primeFactors.card) :
    ∃ P ⊆ d.Q.primeFactors, P.card = 3 ∧
      3*log d.Q ≤ (d.Q.primeFactors.card:ℝ)*(∑ p ∈ P, d.weight p) ∧
      3*log (3*(d.Q.primeFactors.card:ℝ)-9) < ∑ p ∈ P, d.weight p := by
  obtain ⟨P,sub,card,maximal,avg⟩ :=
    exists_weight_maximal d.Q.primeFactors d.weight (k:=3) (by omega)
  rw [d.weight_sum] at avg
  norm_num at avg
  refine ⟨P,sub,card,avg,?_⟩
  let s := d.Q.primeFactors.card
  let o : Fin s ↪o ℕ := d.Q.primeFactors.orderEmbOfFin rfl
  let p (i : ℕ) := if hi : i < s then o ⟨i,hi⟩ else 0
  have mem (i : ℕ) (hi : i < s) : p i ∈ d.Q.primeFactors := by
    simpa only [p,dif_pos hi] using d.Q.primeFactors.orderEmbOfFin_mem rfl ⟨i,hi⟩
  have p_lt (i j : ℕ) (ij : i < j) (hj : j < s) : p i < p j := by
    have hi := ij.trans hj
    simpa only [p,dif_pos hi,dif_pos hj] using o.strictMono (show (⟨i,hi⟩:Fin s) < ⟨j,hj⟩ from ij)
  apply Numeric.three_largest_weight_lower (p := p) (e := fun i => d.Q.factorization (p i)) (s:=s)
  · exact hs
  · exact fun i hi => Nat.prime_of_mem_primeFactors (mem i hi)
  · exact fun i hi => p_lt i (i+1) (by omega) hi
  · intro i hi
    obtain ⟨prime,divides,_⟩ := Nat.mem_primeFactors.mp (mem i hi)
    exact prime.factorization_pos_of_dvd d.positive.ne' divides
  · intro i j k ij jk ks
    have ik := ij.trans jk
    have hpi := p_lt i j ij (jk.trans ks)
    have hpj := p_lt j k jk ks
    have hpk := p_lt i k ik ks
    let A : Finset ℕ := {p i,p j,p k}
    have subA : A ⊆ d.Q.primeFactors := by
      intro x hx
      simp only [A,mem_insert,mem_singleton] at hx
      rcases hx with rfl|rfl|rfl
      · exact mem i (ik.trans ks)
      · exact mem j (jk.trans ks)
      · exact mem k ks
    have cardA : A.card = 3 := by simp [A,card_insert_of_notMem,hpi.ne,hpj.ne,hpk.ne]
    have bound := maximal A subA cardA
    simp only [A,sum_insert (show p i ∉ ({p j,p k}:Finset ℕ) by simp [hpi.ne,hpk.ne]),
      sum_insert (show p j ∉ ({p k}:Finset ℕ) by simp [hpj.ne]),sum_singleton] at bound
    simpa [weight,block,add_assoc] using bound

private theorem log_fifteen_base : 40 < 15 * log 15 := by
  have hl := log_le_sub_one_of_pos (show 0 < (16:ℝ)/15 by norm_num)
  rw [log_div (by norm_num) (by norm_num)] at hl
  rw [show (16:ℝ) = 2^4 by norm_num,log_pow] at hl
  linarith [log_two_gt_d9]

private theorem suffix_mean_cap {s : ℕ} (hs : 8 ≤ s) :
    (s:ℝ)*((8*s-7:ℕ):ℝ)*sqrt (3/8:ℝ) ≤ 2*((s:ℝ)-1)*((5/2:ℝ)*s) := by
  have sr : (8:ℝ) ≤ s := by exact_mod_cast hs
  have root : sqrt (3/8:ℝ) ≤ 49/80 := (sqrt_le_iff).2 (by norm_num)
  have nat : 7 ≤ 8*s := by omega
  rw [Nat.cast_sub nat]
  push_cast
  have z : (8*(s:ℝ)-7)*sqrt (3/8:ℝ) ≤ 5*((s:ℝ)-1) := by
    have u := mul_le_mul_of_nonneg_left root (show 0 ≤ 8*(s:ℝ)-7 by linarith)
    nlinarith
  have u := mul_le_mul_of_nonneg_left z (show 0 ≤ (s:ℝ) by positivity)
  linarith
end StrongRudin.RootData
#print axioms StrongRudin.RootData.heaviest_three
namespace StrongRudin.RootData
open Finset Real
variable {K : ℕ} {q a : ℤ} (d : RootData K q a)

/-- §4, from the actual tail interval to the stronger three-column
conclusion. The exact width assumption comes from minimality. -/
theorem three_column_of_tail (hs : 8 ≤ d.Q.primeFactors.card)
    (tail : ∀ B : ℕ, 2 ≤ B → B ≤ K → ∃ A : ℝ, ∀ i : Fin K, K-B ≤ i.val →
      A ≤ (d.x i:ℝ)/sqrt (q:ℝ) ∧ (d.x i:ℝ)/sqrt (q:ℝ) ≤ A+(B:ℝ)*sqrt (3/8:ℝ)) :
    K ≤ 8*(d.Q.primeFactors.card-1) := by
  let s := d.Q.primeFactors.card
  let B := 8*s-7
  by_contra! big
  have hB : B ≤ K := by dsimp [B]; omega
  have B2 : 2 ≤ B := by dsimp [B]; omega
  obtain ⟨A,hA⟩ := tail B B2 hB
  obtain ⟨P,hP,cP,wA,wP⟩ := d.heaviest_three hs
  let p := P.orderEmbOfFin cP
  obtain ⟨S,cS,hS,align⟩ := d.last_three_aligned (s:=s) (by omega) big p
  have ea : ∀ i ∈ S, ∀ j ∈ S, ∀ v ∈ P, d.sign v i = d.sign v j := by
    intro i hi j hj v hv
    obtain ⟨u,e⟩ : v ∈ Set.range p := by rw [range_orderEmbOfFin]; exact hv
    exact e ▸ align i hi j hj u
  let Pwt := ∑ p ∈ P, d.weight p
  let G := (5/2:ℝ)*s
  have sR : (8:ℝ) ≤ s := by exact_mod_cast hs
  have G0 : 0 < G := by dsimp [G]; positivity
  have L0 : 0 < (B:ℝ)*sqrt (3/8:ℝ) := by positivity
  have span : (S.card:ℝ)*((B:ℝ)*sqrt (3/8:ℝ)) ≤ 2*((S.card:ℝ)-1)*G := by
    rw [cS]
    dsimp [B,G]
    simpa [mul_assoc] using (suffix_mean_cap (s:=s) hs)
  have wb := d.three_aligned_span_budget hP ea L0 G0 (by omega)
    (fun i hi => (hA i (hS i hi)).1) (fun i hi => (hA i (hS i hi)).2) span
  rw [cS] at wb
  change (s:ℝ)^2*Pwt ≤ (s:ℝ)*log d.Q + 2*((s:ℝ)*((s:ℝ)-1)*log G) at wb
  change 3*log d.Q ≤ (s:ℝ)*Pwt at wA
  have hspos : (0:ℝ) < s := by linarith
  have hl : (s:ℝ)*Pwt ≤ (3*((s:ℝ)-1))*log G := by
    apply le_of_mul_le_mul_left (a := (s:ℝ)) _ hspos
    nlinarith only [wb, mul_le_mul_of_nonneg_left wA hspos.le]
  have hg : exp ((s:ℝ)*Pwt/(3*((s:ℝ)-1))) ≤ G := by
    have hden : 0 < 3*((s:ℝ)-1) := by linarith
    have hlog : (s:ℝ)*Pwt/(3*((s:ℝ)-1)) ≤ log G :=
      (div_le_iff₀ hden).mpr (by nlinarith only [hl])
    exact (exp_le_exp.mpr hlog).trans_eq (exp_log G0)
  have loss := Numeric.three_weight_to_gap sR wP.le hg
  exact Numeric.three_column_large_end sR log_fifteen_base loss (le_refl G)
end StrongRudin.RootData
#print axioms StrongRudin.RootData.three_column_of_tail

namespace StrongRudin
open Finset Real RudinABC

namespace RootData

/-- Membership in the actual finite list of hits is not a field of RootData. -/
def Actual {K : ℕ} {q a : ℤ} (d : RootData K q a) (N : ℕ) : Prop :=
  ∀ i, d.n i ∈ squareIndices N q a

end RootData

/-- Preserve actual membership when choosing the ordered positive roots. -/
theorem Short.actual_root_data {N K : ℕ} {q a : ℤ} (h : Short N K q a) :
    ∃ d : RootData K q a, d.Actual N := by
  obtain ⟨d⟩ := h.root_data
  have bne : d.b ≠ 0 := by
    intro z
    apply d.prime_not_base d.two_mem
    simp [z]
  have ha : 0 < a := d.base ▸ sq_pos_of_ne_zero bne
  let S := squareIndices N q a
  have card : S.card = K := h.count
  let n := S.orderEmbOfFin card
  have mem (i : Fin K) : n i ∈ S := S.orderEmbOfFin_mem card i
  have hn (i : Fin K) : n i < N ∧ IsSquare (q*n i+a) :=
    (mem_squareIndices ..).mp (mem i)
  have ub (i : Fin K) : 8*n i ≤ 3*K^2 := by
    have e := span_quadratic h.excess
    have le := Nat.mul_le_mul_left 8 (show n i ≤ N-1 by have := (hn i).1; omega)
    rw [pow_two, ← Nat.mul_assoc]
    omega
  have hits (i : Fin K) : ∃ x : ℤ, 0 < x ∧ x^2 = a+q*n i := by
    obtain ⟨z,hz⟩ := (hn i).2
    have hp : 0 < q*n i + a := add_pos_of_nonneg_of_pos
      (mul_nonneg h.positive.le (Int.natCast_nonneg _)) ha
    refine ⟨|z|,abs_pos.mpr ?_,?_⟩
    · intro he
      rw [he, zero_mul] at hz
      omega
    · rw [sq_abs, sq, ← hz, add_comm]
  choose x px hx using hits
  exact ⟨{d with n := n, inc := n.strictMono, bound := ub, x := x, pos := px, hit := hx}, mem⟩

namespace RootData
variable {N K : ℕ} {q a : ℤ} (d : RootData K q a)

/-- The first r+1 roots give r+1 different square positions in the prefix ending at M. -/
private theorem actual_prefix_count (actual : d.Actual N) (r : Fin K) {M : ℕ}
    (inside : d.n r < M) : r.val+1 ≤ QZ M q a := by
  classical
  have hr : r.val+1 ≤ K := r.isLt
  let f : Fin (r.val+1) → ℕ := d.n ∘ Fin.castLE hr
  have le : (Finset.univ : Finset (Fin (r.val+1))).card ≤ (squareIndices M q a).card := by
    apply Finset.card_le_card_of_injOn f
    · intro i _
      have i_le : Fin.castLE hr i ≤ r := Fin.le_iff_val_le_val.mpr (by
        change i.val ≤ r.val
        have := i.isLt
        omega)
      exact (mem_squareIndices ..).mpr ⟨(d.inc.monotone i_le).trans_lt inside,
        ((mem_squareIndices ..).mp (actual (Fin.castLE hr i))).2⟩
    · exact (d.inc.injective.comp (Fin.castLE_injective hr)).injOn
  simpa [QZ] using le

private theorem index_le (r : Fin K) : r.val ≤ d.n r := by
  have hp (i : ℕ) (hi : i < K) : i ≤ d.n ⟨i,hi⟩ := by
    induction i with
    | zero => omega
    | succ i ih =>
      have hi' : i < K := by omega
      have ne : (⟨i,hi'⟩ : Fin K) < ⟨i+1,hi⟩ := Fin.lt_def.mpr (by simp)
      have := d.inc ne
      have := ih hi'
      omega
  exact hp r.val r.isLt

/-- A nonterminal actual hit of rank at least four obeys the prior benchmark. -/
theorem actual_index_lower (h : Short N K q a) (actual : d.Actual N) (r : Fin K)
    (large : 4 ≤ r.val) (notLast : r.val+1 < K) : idx r.val ≤ d.n r := by
  have h6 : 6 ≤ d.n r := by
    by_contra! less
    have lower := d.actual_prefix_count actual r less
    have upper := h.prior 6 (by decide) (by have := h.long; omega) q a h.positive.ne'
    have hc : bench 6 ≤ 4 := bench_le (show 6 ≤ idx 4 by decide)
    omega
  let i : Fin K := ⟨r.val+1,notLast⟩
  have hi : r < i := Fin.lt_def.mpr (by simp [i])
  have ltN := ((mem_squareIndices ..).mp (actual i)).1
  have next := d.inc hi
  have up := h.prior (d.n r+1) (by omega) (by omega) q a h.positive.ne'
  have low := d.actual_prefix_count actual r (show d.n r < d.n r+1 by omega)
  by_contra! bad
  have := bench_le (show d.n r+1 ≤ idx r.val by omega)
  omega

end RootData
end StrongRudin
namespace StrongRudin.RootData
open Finset Real RudinABC
variable {N K : ℕ} {q a : ℤ} (d : RootData K q a)

private theorem normalized_root (i : Fin K) :
    (d.x i:ℝ)/√(q:ℝ) = √(height (q:=q) (a:=a) + d.n i) := by
  have qp := d.step_pos
  have xx : (0:ℝ) < d.x i := by exact_mod_cast d.pos i
  have eq : (d.x i:ℝ)^2 = (a:ℝ) + q*d.n i := by exact_mod_cast d.hit i
  have e : ((d.x i:ℝ)/√(q:ℝ))^2 = height (q:=q) (a:=a) + d.n i := by
    rw [div_pow,sq_sqrt qp.le,eq,add_div,mul_div_cancel_left₀ _ qp.ne']
    rfl
  rw [← e,sqrt_sq (by positivity)]

private theorem sqrt_shift_gap {H u v : ℝ} (hh : 0 ≤ H) (hu : 0 ≤ u) (huv : u ≤ v) :
    √(H+v)-√(H+u) ≤ √v-√u := by
  have hv := hu.trans huv
  have su := sq_sqrt hu
  have sv := sq_sqrt hv
  have stu := sq_sqrt (add_nonneg hh hu)
  have stv := sq_sqrt (add_nonneg hh hv)
  have l := sqrt_le_sqrt (show u ≤ H+u by linarith)
  have r := sqrt_le_sqrt (show v ≤ H+v by linarith)
  have nonneg := sub_nonneg.mpr (sqrt_le_sqrt huv)
  have sum_le : √v+√u ≤ √(H+v)+√(H+u) := add_le_add r l
  have compare := mul_le_mul_of_nonneg_left sum_le nonneg
  have left : (√v-√u)*(√v+√u) = v-u := by nlinarith only [su,sv]
  have right : (√(H+v)-√(H+u))*(√(H+v)+√(H+u)) = v-u := by
    nlinarith only [stu,stv]
  rw [left, ← right] at compare
  by_cases hp : 0 < √(H+v)+√(H+u)
  · exact le_of_mul_le_mul_right compare hp
  · have eq : √(H+v) = √(H+u) := by linarith [sqrt_nonneg (H+u),sqrt_nonneg (H+v)]
    rw [eq,sub_self]
    exact nonneg

private theorem index_sqrt_upper (h : Short N K q a) (actual : d.Actual N) (i : Fin K) :
    √(d.n i:ℝ) ≤ √(3/8:ℝ)*((K:ℝ)-1/3) := by
  have hi := ((mem_squareIndices ..).mp (actual i)).1
  have sq : (2:ℝ)*K+8*d.n i ≤ 3*(K:ℝ)^2 := by
    have e := span_quadratic h.excess
    have le := Nat.mul_le_mul_left 8 (show d.n i ≤ N-1 by omega)
    rw [show 3*(K:ℕ)*K = 3*K^2 by ring] at e
    have i' : 2*K+8*d.n i ≤ 3*K^2 := by omega
    exact_mod_cast i'
  have kn : (1:ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by have := i.isLt; omega)
  have target : (0:ℝ) ≤ √(3/8:ℝ)*((K:ℝ)-1/3) :=
    mul_nonneg (sqrt_nonneg _) (by linarith)
  have compare : (d.n i:ℝ) ≤ (√(3/8:ℝ)*((K:ℝ)-1/3))^2 := by
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3/8)]
    nlinarith only [sq]
  simpa only [sqrt_sq target] using (sqrt_le_sqrt compare)

private theorem index_sqrt_lower (h : Short N K q a) (actual : d.Actual N) (r : Fin K)
    (notLast : r.val+1 < K) :
    √(3/8:ℝ)*((r.val:ℝ)-1/3) ≤ √(d.n r:ℝ) := by
  by_cases zero : r.val = 0
  · rw [zero,Nat.cast_zero]
    have := sqrt_nonneg (d.n r:ℝ)
    have := sqrt_nonneg (3/8:ℝ)
    linarith
  have rp : (1:ℝ) ≤ r.val := by exact_mod_cast (show 1 ≤ r.val by omega)
  have target : (0:ℝ) ≤ √(3/8:ℝ)*((r.val:ℝ)-1/3) :=
    mul_nonneg (sqrt_nonneg _) (by linarith)
  have compare : (√(3/8:ℝ)*((r.val:ℝ)-1/3))^2 ≤ (d.n r:ℝ) := by
    rw [mul_pow,sq_sqrt (by norm_num : (0:ℝ) ≤ 3/8)]
    by_cases large : 4 ≤ r.val
    · have hidx : (idx r.val:ℝ) ≤ d.n r := by
        exact_mod_cast d.actual_index_lower h actual r large notLast
      have rid : 24*(idx r.val:ℝ)+1 = (root r.val:ℝ)^2 := by
        exact_mod_cast root_identity r.val
      have re : (3:ℝ)*r.val+1 ≤ root r.val := by
        have nat : 3*r.val+1 ≤ root r.val := by simp only [root]; split <;> omega
        exact_mod_cast nat
      have re' := pow_le_pow_left₀ (show (0:ℝ) ≤ 3*r.val+1 by positivity) re 2
      nlinarith only [hidx,rid,re',rp]
    · have hidx : (r.val:ℝ) ≤ d.n r := by exact_mod_cast d.index_le r
      rcases (show r.val = 1 ∨ r.val = 2 ∨ r.val = 3 by omega) with z|z|z <;>
        rw [z] at hidx ⊢ <;> exact le_trans (by norm_num) hidx
  simpa only [sqrt_sq target] using (sqrt_le_sqrt compare)

/-- Normalized root-span of the last B true hits. The constant sqrt(3/8)
is exactly the one in Section 4. -/
theorem actual_tail_pair_bound (h : Short N K q a) (actual : d.Actual N) {B : ℕ}
    (small : 2 ≤ B) (big : B ≤ K) (i j : Fin K)
    (it : K-B ≤ i.val) (jt : K-B ≤ j.val) :
    |(d.x i:ℝ)/√(q:ℝ) - (d.x j:ℝ)/√(q:ℝ)| ≤ √(3/8:ℝ)*(B:ℝ) := by
  let r : Fin K := ⟨K-B,by omega⟩
  have rlast : r.val+1 < K := by simp only [r]; omega
  have low := d.index_sqrt_lower h actual r rlast
  have eq : (K:ℝ) - r.val = (B:ℝ) := by simp only [r, Nat.cast_sub big]; ring
  have one (u v : Fin K) (vt : K-B ≤ v.val) :
      (d.x u:ℝ)/√(q:ℝ) - (d.x v:ℝ)/√(q:ℝ) ≤ √(3/8:ℝ)*(B:ℝ) := by
    rw [d.normalized_root,d.normalized_root]
    have smalln : (d.n r:ℝ) ≤ d.n v := by
      exact_mod_cast d.inc.monotone (show r ≤ v from Fin.le_iff_val_le_val.mpr vt)
    have vl := low.trans (sqrt_le_sqrt smalln)
    have uh := d.index_sqrt_upper h actual u
    by_cases hvu : (d.n v:ℝ) ≤ d.n u
    · have gap := sqrt_shift_gap d.height_nonneg (show (0:ℝ) ≤ d.n v by positivity) hvu
      have mul := congrArg (fun w : ℝ => √(3/8:ℝ)*w) eq
      linarith only [gap,vl,uh,mul]
    · have hlt : (d.n u:ℝ) < d.n v := lt_of_not_ge hvu
      have small := sqrt_le_sqrt (add_le_add_left hlt.le (height (q:=q) (a:=a)))
      rw [add_comm (height (q:=q) (a:=a)) (d.n u:ℝ),
        add_comm (height (q:=q) (a:=a)) (d.n v:ℝ)]
      exact (sub_nonpos.mpr small).trans (mul_nonneg (sqrt_nonneg _) (Nat.cast_nonneg _))
  rw [abs_sub_le_iff]
  exact ⟨one i j jt,one j i it⟩

end StrongRudin.RootData
namespace StrongRudin.RootData
open Finset Real RudinABC
variable {N K : ℕ} {q a : ℤ} (d : RootData K q a)

/-- Exact interval handed to three_aligned_span_budget for an actual tail. -/
theorem actual_tail_interval (h : Short N K q a) (actual : d.Actual N) {B : ℕ}
    (small : 2 ≤ B) (big : B ≤ K) :
    ∃ A : ℝ, ∀ i : Fin K, K-B ≤ i.val →
      A ≤ (d.x i:ℝ)/√(q:ℝ) ∧ (d.x i:ℝ)/√(q:ℝ) ≤ A+(B:ℝ)*√(3/8:ℝ) := by
  let r : Fin K := ⟨K-B,by omega⟩
  have rt : K-B ≤ r.val := le_rfl
  refine ⟨(d.x r:ℝ)/√(q:ℝ), fun i it => ⟨?_,?_⟩⟩
  · rw [d.normalized_root,d.normalized_root]
    have n : (d.n r:ℝ) ≤ d.n i := by
      exact_mod_cast d.inc.monotone (show r ≤ i from Fin.le_iff_val_le_val.mpr it)
    apply sqrt_le_sqrt
    linarith
  · have le := (abs_sub_le_iff.mp (d.actual_tail_pair_bound h actual small big i r it rt)).1
    linarith only [le, mul_comm ((B:ℝ)) (√(3/8:ℝ))]

/-- The canonical interval and its exact cap for the weighted absolute-distance
argument. For B=8s-7, the available G is exactly 5s/2. -/
theorem actual_three_tail_budget (h : Short N K q a) (actual : d.Actual N)
    {s : ℕ} (hs : 8 ≤ s) (hK : 8*s-7 ≤ K) :
    ∃ (A L : ℝ), 0 < L ∧
      (∀ i : Fin K, K-(8*s-7) ≤ i.val →
        A ≤ (d.x i:ℝ)/√(q:ℝ) ∧ (d.x i:ℝ)/√(q:ℝ) ≤ A+L) ∧
      (s:ℝ)*L ≤ 2*((s:ℝ)-1)*(5*(s:ℝ)/2) := by
  let B : ℕ := 8*s-7
  have B2 : 2 ≤ B := by dsimp [B]; omega
  have Bcast : (B:ℝ) = 8*(s:ℝ)-7 := by
    dsimp [B]
    rw [Nat.cast_sub (show 7 ≤ 8*s by omega),Nat.cast_mul]
    norm_num
  have Lpos : 0 < (B:ℝ)*√(3/8:ℝ) :=
    mul_pos (by exact_mod_cast (show 0 < B by omega)) (sqrt_pos.2 (by norm_num))
  obtain ⟨A, hA⟩ := d.actual_tail_interval h actual B2 hK
  refine ⟨A, (B:ℝ)*√(3/8:ℝ), Lpos, hA, ?_⟩
  have scale : √(3/8:ℝ) ≤ 35/57 := by
    have H : (3/8:ℝ) ≤ (35/57)^2 := by norm_num
    simpa only [sqrt_sq (by norm_num : (0:ℝ) ≤ 35/57)] using sqrt_le_sqrt H
  have Lbound := mul_le_mul_of_nonneg_left scale (Nat.cast_nonneg B : (0:ℝ) ≤ B)
  rw [Bcast] at Lbound
  have sr : (8:ℝ) ≤ s := by exact_mod_cast hs
  have simple : (B:ℝ)*√(3/8:ℝ) ≤ 5*((s:ℝ)-1) := by
    rw [Bcast]
    linarith only [Lbound,sr]
  calc
    (s:ℝ) * ((B:ℝ)*√(3/8:ℝ)) ≤ (s:ℝ)*(5*((s:ℝ)-1)) :=
      mul_le_mul_of_nonneg_left simple (Nat.cast_nonneg _)
    _ = _ := by ring

end StrongRudin.RootData

#print axioms StrongRudin.Short.actual_root_data
#print axioms StrongRudin.RootData.actual_index_lower
#print axioms StrongRudin.RootData.actual_tail_interval
#print axioms StrongRudin.RootData.actual_three_tail_budget
namespace StrongRudin
/-- The §4 three-column estimate for any descriptor with the same common
difference as the actual ordered hit list. -/
theorem threeColumnBound_verified : ThreeColumnBound := by
  intro N K q a short hk d
  obtain ⟨e,actual⟩ := short.actual_root_data
  have eq : e.Q = d.Q := by have a := e.step; have b := d.step; omega
  have h := e.three_column_of_tail (e.eight_le_primeFactors short hk)
    (fun _ lo hi => e.actual_tail_interval short actual lo hi)
  rw [eq] at h
  omega

/-- The arithmetic determinant input is now closed. -/
theorem determinant_verified : Determinant := determinant_from_threeColumnBound threeColumnBound_verified
end StrongRudin
#print axioms StrongRudin.threeColumnBound_verified
#print axioms StrongRudin.determinant_verified
