import StrongRudin.Gap

/-! A scalar rank bound from the trace inequality. The construction
of F and the estimates on its trace and norm are separate obligations. -/
namespace StrongRudin
open Real

private theorem loss_bound {K s r μ D A B : ℝ}
    (hK : 0 < K) (hs : 32 ≤ s) (hr : 0 ≤ r) (hrs : r ≤ s+1)
    (hd : 0 ≤ D) (hm : s*log s ≤ K*μ)
    (ht : (K*μ)^2 ≤ r*(K*μ^2+D^2))
    (ha : 0 < A) (hks : K ≤ A*s) (hlog : D ≤ B*log s) :
    K-r ≤ A*(33/32)*B^2 := by
  have sp : 0 < s := by linarith
  have lp : 0 < log s := log_pos (by linarith)
  have rp : r ≤ (33/32)*s := by linarith
  by_cases hrk : r ≤ K
  · apply le_of_mul_le_mul_right _ (show 0 < (s*log s)^2 by positivity)
    calc
      (K-r)*(s*log s)^2 ≤ (K-r)*(K*μ)^2 :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hm 2) (sub_nonneg.mpr hrk)
      _ ≤ K*r*D^2 := by linarith only [mul_le_mul_of_nonneg_left ht hK.le]
      _ ≤ A*s*((33/32)*s)*(B*log s)^2 :=
        mul_le_mul (mul_le_mul hks rp hr (by positivity)) (pow_le_pow_left₀ hd hlog 2)
          (sq_nonneg _) (by positivity)
      _ = A*(33/32)*B^2*(s*log s)^2 := by ring
  · exact le_trans (sub_nonpos.mpr (by linarith)) (by positivity)

private theorem last_margin {K s D : ℝ} (hk : 249 ≤ K) (hs : K-5 ≤ s)
    (hD : D = 2*log K - (2*log 2 - log 3)) :
    K*D < 2*(s*log s) := by
  have kp : 0 < K := by linarith
  have hp : 0 < K-5 := by linarith
  have hm := log_le_sub_one_of_pos (div_pos kp hp)
  rw [log_div kp.ne' hp.ne'] at hm
  have hh := (le_div_iff₀ hp).mp (show log K-log (K-5)+1 ≤ K/(K-5) by linarith)
  have hu := log_le_sub_one_of_pos (show 0 < K/2^8 by positivity)
  rw [log_div kp.ne' (by norm_num), log_pow] at hu
  norm_num at hu
  have hc : (0.28:ℝ) < 2*log 2 - log 3 := by
    linarith [log_two_gt_d9, log_three_lt_d9]
  have hx : 10*(1+log K) < K*(2*log 2-log 3) := by
    linarith [log_two_lt_d9, mul_lt_mul_of_pos_left hc kp]
  have hs' : (K-5)*log (K-5) ≤ s*log s :=
    mul_le_mul hs (log_le_log hp hs) (log_nonneg (by linarith)) (by linarith)
  rw [hD]
  linarith only [hh,hx,hs']

/-- The trace estimate and the prime-product lower bound force rank at
least K-3. No eigenvalue estimates or concavity in s are required. -/
theorem rank_from_trace {K s r : ℕ} {μ D : ℝ}
    (hk : 249 ≤ K) (hks : K ≤ 8*s)
    (hrs : r ≤ s+1)
    (hD : D = 2*log K - (2*log 2 - log 3))
    (hm : (s:ℝ)*log s ≤ K*μ)
    (ht : ((K:ℝ)*μ)^2 ≤ r*((K:ℝ)*μ^2+D^2)) :
    K ≤ r + 3 := by
  have k : (249:ℝ) ≤ K := by exact_mod_cast hk
  have sp : (32:ℝ) ≤ s := by exact_mod_cast (show 32 ≤ s by omega)
  have ks : (K:ℝ) ≤ 8*s := by exact_mod_cast hks
  have rs : (r:ℝ) ≤ s+1 := by exact_mod_cast hrs
  have kp : (0:ℝ) < K := by linarith
  have spos : (0:ℝ) < s := by linarith
  have rp : (0:ℝ) ≤ r := by positivity
  have ls := log_le_log (show (0:ℝ) < 2^5 by norm_num)
    (show (2:ℝ)^5 ≤ s by linarith)
  rw [log_pow] at ls
  norm_num at ls
  have lk := log_le_log (show (0:ℝ) < 2 by norm_num) (show (2:ℝ) ≤ K by linarith)
  have dp : 0 ≤ D := by linarith [log_three_gt_d9]
  have dsmall : D < 2*log K := by linarith [log_two_gt_d9,log_three_lt_d9]
  have step := fun (A B : ℝ) (a : 0 < A) (u : (K:ℝ) ≤ A*s) (v : D ≤ B*log s) =>
    loss_bound kp sp rp rs dp hm ht a u v
  have coarse := log_le_log kp ks
  rw [show (8:ℝ) = 2^3 by norm_num, log_mul (by norm_num) spos.ne', log_pow] at coarse
  norm_num at coarse
  have first := step 8 (16/5) (by norm_num) ks (by linarith)
  have mid : (K:ℝ) ≤ 2*s := by linarith
  have better := log_le_log kp mid
  rw [log_mul (by norm_num) spos.ne'] at better
  have second := step 2 (12/5) (by norm_num) mid (by linarith)
  have near : (K:ℝ) ≤ (10/9)*s := by linarith
  have fine := log_le_log kp near
  rw [log_mul (by norm_num) spos.ne'] at fine
  have third := step (10/9) 2 (by norm_num) near (by
    linarith [log_le_sub_one_of_pos (show (0:ℝ)<10/9 by norm_num),log_two_gt_d9,log_three_lt_d9])
  have rr : K < r+5 := by exact_mod_cast (show (K:ℝ) < r+5 by linarith)
  have sf : (K:ℝ)-5 ≤ s := by
    have : (K:ℝ) ≤ s+5 := by exact_mod_cast (show K ≤ s+5 by omega)
    linarith
  have big := last_margin k sf hD
  have dm : D < 2*μ := by
    apply lt_of_mul_lt_mul_left _ kp.le
    linarith
  by_contra! h
  have def4 : (r:ℝ)+4 ≤ K := by exact_mod_cast (show r+4 ≤ K by omega)
  have sq := pow_lt_pow_left₀ dm dp (by decide : (2:ℕ) ≠ 0)
  have a := mul_lt_mul_of_pos_left sq kp
  have b := mul_le_mul_of_nonneg_right def4 (show 0 ≤ (K:ℝ)*μ^2+D^2 by positivity)
  linarith only [ht,a,b,sq_nonneg D]

end StrongRudin
