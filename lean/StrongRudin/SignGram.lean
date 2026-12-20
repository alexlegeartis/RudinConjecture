import StrongRudin.RootSigns
import StrongRudin.OddSignRank

/-! The weighted sign matrix and its two off-diagonal bounds, with no
hypothesis on the number of prime divisors. -/
noncomputable section
namespace StrongRudin.RootData
open Finset Real

variable {K : ℕ} {q a : ℤ} (d : RootData K q a)

def weight (p : ℕ) : ℝ := log (d.block p)

def column (p : ℕ) (i : Fin K) : ℝ := d.sign p i

def gram (i j : Fin K) : ℝ :=
  ∑ p ∈ d.Q.primeFactors, d.weight p * d.column p j * d.column p i

theorem weight_sum : (∑ p ∈ d.Q.primeFactors, d.weight p) = log d.Q := by
  have prod : (∏ p ∈ d.Q.primeFactors, (d.block p:ℝ)) = d.Q := by
    exact_mod_cast d.block_prod
  calc
    _ = log (∏ p ∈ d.Q.primeFactors, (d.block p:ℝ)) :=
      (log_prod (fun p h => (Nat.cast_pos.mpr (d.block_pos h)).ne')).symm
    _ = _ := by rw [prod]

theorem gram_diag (i : Fin K) : d.gram i i = log d.Q := by
  rw [← d.weight_sum]
  apply sum_congr rfl
  intro p _
  unfold column
  rcases d.sign_cases p i with h|h <;> simp [h]

theorem gram_split (i j : Fin K) :
    d.gram i j =
    (∑ p ∈ d.Q.primeFactors with d.sign p i = d.sign p j, d.weight p) -
    (∑ p ∈ d.Q.primeFactors with d.sign p i ≠ d.sign p j, d.weight p) := by
  rw [sum_filter, sum_filter, ← sum_sub_distrib]
  apply sum_congr rfl
  intro p _
  unfold column
  rcases d.sign_cases p i with l|l <;> rcases d.sign_cases p j with r|r <;> norm_num [l,r]

theorem log_dvd {S : Finset ℕ} (sub : S ⊆ d.Q.primeFactors) {z : ℤ}
    (nz : z ≠ 0) (hd : 2*(↑(∏ p ∈ S, d.block p):ℤ) ∣ z) :
    2*(∑ p ∈ S, d.weight p) - log d.Q ≤ 2*log (|(z:ℝ)| / √(q:ℝ)) := by
  have zp : (0:ℝ) < |(z:ℝ)| := abs_pos.mpr (by exact_mod_cast nz)
  have qp : (0:ℝ) < d.Q := by exact_mod_cast d.positive
  have qval : (q:ℝ) = 2^2*(d.Q:ℝ) := by norm_num;exact_mod_cast d.step
  have pp : 0 < ∏ p ∈ S, d.block p := prod_pos fun _ h => d.block_pos (sub h)
  have hz := Int.le_of_dvd (abs_pos.mpr nz) (show 2*(↑(∏ p ∈ S, d.block p):ℤ) ∣ |z| by
    rw [← Int.natCast_natAbs, Int.dvd_natAbs];exact hd)
  have lt : (2:ℝ)*(↑(∏ p ∈ S, d.block p):ℝ) ≤ |(z:ℝ)| := by exact_mod_cast hz
  have hlog := log_le_log (by positivity) lt
  rw [log_mul (by norm_num) (by positivity), Nat.cast_prod, log_prod
    (fun p hp => (Nat.cast_pos.mpr (d.block_pos (sub hp))).ne')] at hlog
  rw [qval, log_div zp.ne' (by positivity), log_sqrt (by positivity),
    log_mul (by norm_num) qp.ne', log_pow]
  norm_num at hlog ⊢
  unfold weight
  linarith

/-- Both pair-distance estimates, with sums and differences in the
same normalization as the centered-entry lemma. -/
theorem pair_bounds {i j : Fin K} (ne : i ≠ j) :
    -2*log (((d.x i:ℝ) + d.x j)/√(q:ℝ)) ≤ d.gram i j ∧
    d.gram i j ≤ 2*log (|(d.x i:ℝ) - d.x j|/√(q:ℝ)) := by
  have p := d.pos i
  have r := d.pos j
  have sl := d.log_dvd (filter_subset _ _) (show d.x i + d.x j ≠ 0 by omega)
    (d.opposite_dvd i j)
  have dl := d.log_dvd (filter_subset _ _) (sub_ne_zero.mpr (d.roots_ne ne))
    (d.same_dvd i j)
  rw [Int.cast_add, abs_of_pos (by positivity)] at sl
  rw [Int.cast_sub] at dl
  have w := sum_filter_add_sum_filter_not d.Q.primeFactors
    (fun p => d.sign p i = d.sign p j) d.weight
  rw [d.weight_sum] at w
  rw [d.gram_split]
  constructor <;> linarith only [w,sl,dl]

def height {q a : ℤ} : ℝ := (a:ℝ)/q
def radius (K : ℕ) : ℝ := 3*(K:ℝ)^2/8
def shift (K : ℕ) (q a : ℤ) : ℝ := log (2*(height (q:=q) (a:=a) + radius K)/radius K)

include d in
theorem step_pos : (0:ℝ) < q := by
  have := d.positive
  rw [d.step]
  positivity

include d in
theorem height_nonneg : 0 ≤ height (q:=q) (a:=a) := by
  have ha : 0 ≤ a := by rw [← d.base];exact sq_nonneg _
  exact div_nonneg (by exact_mod_cast ha) d.step_pos.le

theorem root_range (i : Fin K) :
    √(height (q:=q) (a:=a)) ≤ (d.x i:ℝ)/√(q:ℝ) ∧
    (d.x i:ℝ)/√(q:ℝ) ≤ √(height (q:=q) (a:=a) + radius K) := by
  have qp := d.step_pos
  have xx : (0:ℝ) < d.x i := by exact_mod_cast d.pos i
  have eq : (d.x i:ℝ)^2 = (a:ℝ) + q*d.n i := by exact_mod_cast d.hit i
  have e : ((d.x i:ℝ)/√(q:ℝ))^2 = height (q:=q) (a:=a) + d.n i := by
    rw [div_pow,sq_sqrt qp.le,eq,add_div,mul_div_cancel_left₀ _ qp.ne']
    rfl
  have ni : (d.n i:ℝ) ≤ radius K := by
    have h : (8:ℝ)*d.n i ≤ 3*(K:ℝ)^2 := by exact_mod_cast d.bound i
    unfold radius
    linarith
  have rt := sqrt_sq (show 0 ≤ (d.x i:ℝ)/√(q:ℝ) by positivity)
  rw [e] at rt
  rw [← rt]
  exact ⟨sqrt_le_sqrt (by simp),sqrt_le_sqrt (by linarith)⟩

include d in
theorem shift_nonneg (hk : 0 < K) : 0 ≤ shift K q a := by
  have hn := d.height_nonneg
  have hy : 0 < radius K := by unfold radius;positivity
  exact log_nonneg ((le_div_iff₀ hy).mpr (by linarith))

/-- All off-diagonal entries satisfy the bound used by odd_sign_rank. -/
theorem centered (hk : 0 < K) {i j : Fin K} (ne : i ≠ j) :
    |d.gram i j + shift K q a| ≤ log (2*radius K) := by
  have qp := d.step_pos
  have hi := d.pos i
  have hj := d.pos j
  have hx : (d.x i:ℝ) ≠ d.x j := by exact_mod_cast d.roots_ne ne
  have hn := d.height_nonneg
  have hy : 0 < radius K := by unfold radius;positivity
  have hb := add_pos_of_nonneg_of_pos hn hy
  obtain ⟨lo,up⟩ := d.pair_bounds ne
  obtain ⟨li,ui⟩ := d.root_range i
  obtain ⟨lj,uj⟩ := d.root_range j
  refine centered_entry hb hy (by positivity) (div_pos (abs_pos.mpr (sub_ne_zero.mpr hx))
    (by positivity)) ?_ ?_ lo up
  · rw [add_div]
    linarith
  · have norm (x : ℝ) : |x| / √(q:ℝ) = |x / √(q:ℝ)| := by
      rw [abs_div, abs_of_pos (sqrt_pos.2 qp)]
    rw [norm, sub_div]
    have le := sqrt_le_sqrt (le_add_of_nonneg_right hy.le :
      height (q:=q) (a:=a) ≤ height (q:=q) (a:=a) + radius K)
    have range : √(height (q:=q) (a:=a) + radius K) - √(height (q:=q) (a:=a)) ≤
        radius K / √(height (q:=q) (a:=a) + radius K) := by
      apply (le_div_iff₀ (sqrt_pos.2 hb)).mpr
      nlinarith [sq_sqrt hn, sq_sqrt hb.le, sqrt_nonneg (height (q:=q) (a:=a))]
    rw [abs_le]
    constructor <;> linarith

end StrongRudin.RootData
