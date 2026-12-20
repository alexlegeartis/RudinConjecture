import StrongRudin.Gap
import StrongRudin.Primes

/-! Comparison of the two determinant bounds from K = 249 onwards.
The prime set may be any K - 11 distinct odd primes. -/
namespace StrongRudin
open Real Finset

noncomputable def hadamardBound (K W : ℝ) : ℝ :=
  K/2 * log K + 21 * log (3*K^2/8) + 3*K*W/(K-1)

noncomputable def divisibilityBound (K : ℝ) (S : Finset ℕ) : ℝ :=
  6 * log (↑(∏ p ∈ S, p) : ℝ) + (K-12)*log 2

private noncomputable def majorant (K : ℝ) : ℝ :=
  (K/2+42)*log K + 32*K + 33

private theorem upper_le {K W : ℝ} (hk : 249 ≤ K) (hw : 3*W < 32*K) :
    hadamardBound K W ≤ majorant K := by
  have hp : 0 < K := by linarith
  have hy := log_le_log (by positivity : 0 < 3*K^2/8)
    (show 3*K^2/8 ≤ K^2 by nlinarith)
  rw [log_pow] at hy
  norm_num at hy
  have hq : 3*K*W/(K-1) ≤ 32*K+33 := by
    apply (div_le_iff₀ (by linarith : 0 < K-1)).mpr
    nlinarith [mul_lt_mul_of_pos_left hw hp]
  unfold hadamardBound majorant
  linarith

private theorem increment {x p : ℝ} (hx : 249 ≤ x) (hp : 1500 ≤ p) (h : x ≤ 2*p) :
    majorant (x+1) < majorant x + 6 * log p + log 2 := by
  have hx' : 0 < x := by linarith
  have hp' : 0 < p := by linarith
  have hlog := log_le_log hx' h
  rw [log_mul (by norm_num) hp'.ne'] at hlog
  have hmin := log_le_log (by norm_num : (0:ℝ) < 2^10) (show (2:ℝ)^10 ≤ p by linarith)
  rw [log_pow] at hmin
  norm_num at hmin
  have ht := log_le_sub_one_of_pos (by positivity : 0 < (x+1)/x)
  rw [log_div (by positivity) hx'.ne', le_sub_iff_add_le, le_div_iff₀ hx'] at ht
  have hstep := mul_nonneg (show 0 ≤ x/2-42.5 by linarith)
    (sub_nonneg.mpr (log_le_log hx' (show x ≤ x+1 by linarith)))
  unfold majorant
  linarith [log_two_gt_d9]

private theorem lower_gt (K : ℕ) (hk : 249 ≤ K) (S : Finset ℕ) (hp : OddPrimes S)
    (hc : S.card = K-11) : majorant K < divisibilityBound K S := by
  induction K, hk using Nat.le_induction generalizing S with
  | base =>
    have h0 : (2:ℝ)^2108 ≤ (↑(∏ p ∈ S, p) : ℝ) := by
      have cast_power (n : ℕ) (hn : 2^n ≤ ∏ p ∈ S, p) :
          (2:ℝ)^n ≤ (↑(∏ p ∈ S, p) : ℝ) := by exact_mod_cast hn
      exact cast_power 2108 (large_product hp hc)
    have h1 := log_le_log (by positivity) h0
    have h2 := log_le_log (by norm_num : (0:ℝ) < 249) (show (249:ℝ) ≤ 2^8 by norm_num)
    rw [log_pow] at h1 h2
    unfold majorant divisibilityBound
    norm_num at h1 h2 ⊢
    linarith [log_two_gt_d9]
  | succ k hk ih =>
    have hn : S.Nonempty := card_pos.mp (by omega)
    let p := S.max' hn
    have hmem : p ∈ S := S.max'_mem hn
    obtain ⟨hmax, hcard⟩ := large_max hp (by omega) hn
    change 1500 ≤ p at hmax
    change S.card ≤ p + 1 at hcard
    have hinc := increment (x := (k:ℝ)) (p := (p:ℝ)) (by exact_mod_cast hk)
      (by exact_mod_cast hmax) (by exact_mod_cast (show k ≤ 2*p by omega))
    have he : OddPrimes (S.erase p) := fun i hi => hp i (mem_erase.mp hi).2
    have hstep := ih _ he (by rw [card_erase_of_mem hmem]; omega)
    have hpos : 0 < ∏ i ∈ S.erase p, i := prod_pos fun i hi => (he i hi).2.pos
    have hp' : 0 < p := by omega
    unfold divisibilityBound at hstep ⊢
    rw [Nat.cast_succ, ← prod_erase_mul S (fun i => i) hmem, Nat.cast_mul,
      log_mul (by positivity) (by positivity)]
    linarith

/-- The scalar end of the determinant argument with no upper cutoff. -/
theorem determinant_gap {K : ℕ} {W : ℝ} (hk : 249 ≤ K) (hw : 3*W < 32*K)
    {S : Finset ℕ} (hp : OddPrimes S) (hc : S.card = K-11) :
    hadamardBound K W < divisibilityBound K S :=
  (upper_le (by exact_mod_cast hk) hw).trans_lt (lower_gt K hk S hp hc)

end StrongRudin
