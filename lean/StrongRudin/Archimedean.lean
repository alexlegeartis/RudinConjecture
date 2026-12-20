import StrongRudin.ActualWindowUpper
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.LinearCombination

namespace StrongRudin.Archimedean
open Real

/-- Square of the determinant-one archimedean norm on (a,b,b−a). -/
noncomputable def normSquared (a b : ℂ) : ℝ :=
  (Complex.normSq a + Complex.normSq b + Complex.normSq (b-a))/sqrt 3

noncomputable def tripNorm (a b : ℂ) : ℝ := sqrt (normSquared a b)

/-- The exact lifted triple has third coordinate `-(r-s)^2`. -/
noncomputable def stepASquared (r s : ℂ) : ℝ :=
  normSquared (2*(r^2+s^2)) ((r+s)^2)

theorem mark_third (r s : ℂ) : (r+s)^2 - 2*(r^2+s^2) = -(r-s)^2 := by ring

/-- Average over the four options for the second root, fixing the first. -/
noncomputable def fourMean (f : ℂ → ℝ) (s : ℂ) : ℝ :=
  (f s + f (-s) + f (Complex.I*s) + f (-(Complex.I*s)))/4

/-- Exact two-root moment at infinity, including the quartic mixed term.
The result depends only on the two fourth powers, so a second independent
rotation of r leaves the answer unchanged. -/
theorem four_mean_step_sq (r s : ℂ) :
    fourMean (stepASquared r) s =
      (6*(Complex.normSq r^2 + Complex.normSq s^2) +
        8*(Complex.normSq r)*(Complex.normSq s))/sqrt 3 := by
  unfold fourMean stepASquared normSquared
  simp only [mark_third, Complex.normSq_neg]
  have h3 : sqrt (3:ℝ) ≠ 0 := (sqrt_pos.2 (by norm_num : (0:ℝ)<3)).ne'
  field_simp
  simp only [Complex.normSq_apply, pow_two, Complex.mul_re, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.I_re, Complex.I_im]
  norm_num
  ring

end StrongRudin.Archimedean
namespace StrongRudin.Archimedean
open Real
private theorem normSquared_nonneg (a b : ℂ) : 0 ≤ normSquared a b :=
  div_nonneg (by positivity [Complex.normSq_nonneg a,Complex.normSq_nonneg b,
    Complex.normSq_nonneg (b-a)]) (sqrt_nonneg _)

theorem normSquared_pos {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : 0 < normSquared a b := by
  apply div_pos _ (sqrt_pos.2 (by norm_num : (0:ℝ)<3))
  have ha := Complex.normSq_nonneg a
  have hb := Complex.normSq_nonneg b
  have hc := Complex.normSq_nonneg (b-a)
  rcases h with h|h
  · linarith [Complex.normSq_pos.mpr h]
  · linarith [Complex.normSq_pos.mpr h]

theorem tripNorm_pos {a b : ℂ} (h : a ≠ 0 ∨ b ≠ 0) : 0 < tripNorm a b :=
  sqrt_pos.2 (normSquared_pos h)

theorem stepASquared_pos {r s : ℂ} (h : r ≠ 0) : 0 < stepASquared r s := by
  apply normSquared_pos
  by_contra! z
  have z₃ : r+s=0 := by by_contra h; exact pow_ne_zero 2 h z.2
  have hs : s = -r := eq_neg_of_add_eq_zero_right z₃
  have hz₄ : r^2 = 0 := by
    have z₄ : (4:ℂ)*r^2 = 0 := by
      simpa only [hs,neg_sq,← two_mul,show (2:ℂ)*2 = 4 by norm_num, ← mul_assoc] using z.1
    exact (mul_eq_zero.mp z₄).resolve_left (by norm_num)
  exact pow_ne_zero 2 h hz₄

theorem four_mean_step_sq_of_pow {a b r s : ℂ} (ra : r^4 = a) (sb : s^4 = b) :
    fourMean (stepASquared r) s =
      (6*(‖a‖+‖b‖)+8*sqrt (‖a‖*‖b‖))/sqrt 3 := by
  rw [four_mean_step_sq, ← ra, ← sb, norm_pow, norm_pow]
  have ha : ‖r‖ ^ 4 = Complex.normSq r ^ 2 := by rw [← Complex.sq_norm]; ring
  have hb : ‖s‖ ^ 4 = Complex.normSq s ^ 2 := by rw [← Complex.sq_norm]; ring
  rw [ha,hb, ← mul_pow, sqrt_sq (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)), mul_assoc]

/-- The sharp uniform transition bound quoted in the manuscript, using
the actual determinant-one norm, not the ordinary coordinate sup norm. -/
theorem four_mean_step_sq_le {a b r s : ℂ} (ra : r^4 = a) (sb : s^4 = b) :
    fourMean (stepASquared r) s ≤ 10*sqrt (2/sqrt 3)*tripNorm a b := by
  rw [four_mean_step_sq_of_pow ra sb]
  have h3 : 0 < sqrt (3:ℝ) := sqrt_pos.2 (by norm_num)
  have hp := norm_nonneg a
  have hq := norm_nonneg b
  have hab := mul_nonneg hp hq
  have hroot : 2*sqrt (‖a‖ * ‖b‖) ≤ ‖a‖ + ‖b‖ := by
    have e := sq_sqrt hab
    have ep : 0 ≤ 2*sqrt (‖a‖ * ‖b‖) := by positivity
    apply le_of_not_gt
    intro contra
    have sqContra := pow_lt_pow_left₀ contra (add_nonneg hp hq) (by decide : 2 ≠ 0)
    nlinarith [sq_nonneg (‖a‖-‖b‖)]
  have sroot : ‖a‖+‖b‖ ≤ sqrt (2*(Complex.normSq a + Complex.normSq b + Complex.normSq (b-a))) := by
    have hn : 0 ≤ 2*(Complex.normSq a + Complex.normSq b + Complex.normSq (b-a)) := by positivity [Complex.normSq_nonneg a,Complex.normSq_nonneg b,Complex.normSq_nonneg (b-a)]
    apply le_of_not_gt
    intro contra
    have sqContra := pow_lt_pow_left₀ contra (sqrt_nonneg _) (by decide : 2 ≠ 0)
    rw [sq_sqrt hn] at sqContra
    nlinarith [sq_nonneg (‖a‖ - ‖b‖),Complex.sq_norm a, Complex.sq_norm b, Complex.normSq_nonneg (b-a)]
  calc
    _ ≤ 10*(‖a‖+‖b‖)/sqrt 3 := by
      apply (div_le_div_iff_of_pos_right h3).2
      linarith
    _ ≤ 10*sqrt (2*(Complex.normSq a + Complex.normSq b + Complex.normSq (b-a)))/sqrt 3 :=
      (div_le_div_iff_of_pos_right h3).2 (by linarith)
    _ = _ := by
      unfold tripNorm normSquared
      rw [mul_assoc, ← sqrt_mul (by positivity : (0:ℝ) ≤ 2/sqrt 3)]
      rw [show 2 / sqrt (3:ℝ) * ((Complex.normSq a + Complex.normSq b + Complex.normSq (b-a))/sqrt 3) =
          2*(Complex.normSq a + Complex.normSq b + Complex.normSq (b-a))/(sqrt 3)^2 by ring]
      rw [sqrt_div (by positivity [Complex.normSq_nonneg a,Complex.normSq_nonneg b,Complex.normSq_nonneg (b-a)]),
        sqrt_sq h3.le, mul_div_assoc]
end StrongRudin.Archimedean
#print axioms StrongRudin.Archimedean.four_mean_step_sq_le
namespace StrongRudin.Archimedean
open Real

/-- Jensen in logarithmic form, including the possibility that M is a
strict upper bound on the four point arithmetic mean. -/
theorem four_mean_log_le {f : ℂ → ℝ} {s : ℂ} {M : ℝ} (hM : 0 < M)
    (h : ∀ t, 0 < f t) (cap : fourMean f s ≤ M) :
    fourMean (fun t => log (f t)) s ≤ log M := by
  have tangent (t : ℂ) : log (f t) ≤ log M + f t/M - 1 := by
    have z := log_le_sub_one_of_pos (div_pos (h t) hM)
    rw [log_div (h t).ne' hM.ne'] at z
    linarith only [z]
  unfold fourMean at cap ⊢
  have zz : (f s+f (-s)+f (Complex.I*s)+f (-(Complex.I*s)))/M ≤ 4 := by
    apply (div_le_iff₀ hM).mpr
    linarith only [cap]
  have zz' :
      f s/M + f (-s)/M + f (Complex.I*s)/M + f (-(Complex.I*s))/M ≤ 4 := by
    simpa only [add_div] using zz
  linarith only [tangent s,tangent (-s),tangent (Complex.I*s),tangent (-(Complex.I*s)),zz']

private theorem log_step_coefficient :
    log (10*sqrt (2/sqrt (3:ℝ)))/2 < 1.19 := by
  have sp : 0 < sqrt (3:ℝ) := sqrt_pos.2 (by norm_num)
  have hp : 0 < (2:ℝ)/sqrt 3 := by positivity
  rw [log_mul (by norm_num) (sqrt_pos.2 hp).ne',
    log_sqrt hp.le, log_div (by norm_num) sp.ne',
    log_sqrt (by norm_num : (0:ℝ) ≤ 3),
    show (10:ℝ) = 2*5 by norm_num, log_mul (by norm_num) (by norm_num)]
  linarith [log_two_lt_d9, log_three_gt_d9, log_five_lt_d9]

/-- The actual conditional expected log of the new determinant-one norm.
The root inputs may be chosen with arbitrary phases, since their powers
are the two current coordinates. -/
theorem log_step_mean {a b r s : ℂ} (ha : a ≠ 0) (ra : r^4 = a) (sb : s^4 = b) :
    fourMean (fun t => log (tripNorm (2*(r^2+t^2)) ((r+t)^2))) s ≤
      (log (tripNorm a b))/2 + 1.19 := by
  have hp := tripNorm_pos (a := a) (b := b) (Or.inl ha)
  have hr : r ≠ 0 := by
    intro e; apply ha; rw [← ra,e]; norm_num
  have spart : 0 < sqrt (2 / sqrt (3:ℝ)) := by positivity
  let S := 10*sqrt (2 / sqrt (3:ℝ))
  have Spos : 0 < S := by dsimp [S]; positivity
  have bound := four_mean_log_le (f := stepASquared r) (s := s) (M := S * tripNorm a b)
     (mul_pos Spos hp) (fun t => stepASquared_pos (s := t) hr) (four_mean_step_sq_le ra sb)
  rw [log_mul Spos.ne' hp.ne'] at bound
  have e (t : ℂ) :
      log (tripNorm (2*(r^2+t^2)) ((r+t)^2)) = log (stepASquared r t)/2 := by
    unfold tripNorm
    change log (sqrt (stepASquared r t)) = _
    rw [log_sqrt (stepASquared_pos hr).le]
  simp only [fourMean,e]
  unfold fourMean at bound
  have z : log S / 2 < 1.19 := log_step_coefficient
  linarith only [bound,z]

theorem fourth_root_options {z s : ℂ} (h : z^4 = s^4) :
    z=s ∨ z=-s ∨ z=Complex.I*s ∨ z=-(Complex.I*s) := by
  have i2 : Complex.I*Complex.I = -1 := Complex.I_mul_I
  have f : (z-s)*(z+s)*(z-Complex.I*s)*(z+Complex.I*s) = z^4-s^4 := by
    calc
      _ = z^4 - s^2*z^2 - (Complex.I*Complex.I)*s^2*z^2 +
          (Complex.I*Complex.I)*s^4 := by ring
      _ = _ := by rw [i2]; ring
  have zz : (z-s)*(z+s)*(z-Complex.I*s)*(z+Complex.I*s)=0 := by rw [f,h,sub_self]
  rcases mul_eq_zero.mp zz with w|w
  · rcases mul_eq_zero.mp w with w|w
    · rcases mul_eq_zero.mp w with w|w
      · exact Or.inl (sub_eq_zero.mp w)
      · exact Or.inr (Or.inl (eq_neg_of_add_eq_zero_left w))
    · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp w)))
  · exact Or.inr (Or.inr (Or.inr (eq_neg_of_add_eq_zero_left w)))

end StrongRudin.Archimedean
#print axioms StrongRudin.Archimedean.log_step_mean
#print axioms StrongRudin.Archimedean.fourth_root_options
namespace StrongRudin.Archimedean
open Real
noncomputable def lifted (r s : ℂ) : ℂ × ℂ := (2*(r^2+s^2),(r+s)^2)

theorem lifted_admissible {a b r s : ℂ} (ab : a ≠ b) (ra : r^4 = a) (sb : s^4 = b) :
    (lifted r s).1 ≠ 0 ∧ (lifted r s).2 ≠ 0 ∧ (lifted r s).1 ≠ (lifted r s).2 := by
  have forbidden (z : r^2 = s^2 ∨ r^2 = -(s^2)) : False := by
    apply ab
    rw [← ra, ← sb, show r^(4:ℕ) = (r^2)^2 by ring,
      show s^(4:ℕ) = (s^2)^2 by ring]
    rcases z with z|z
    · rw [z]
    · rw [z]; ring
  refine ⟨?_,?_,?_⟩
  · intro h
    have e : r^2+s^2 = 0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
    exact forbidden (Or.inr (eq_neg_of_add_eq_zero_left e))
  · intro h
    have e : r+s=0 := by by_contra ne; exact pow_ne_zero 2 ne h
    exact forbidden (Or.inl (by rw [eq_neg_of_add_eq_zero_left e]; ring))
  · intro h
    have eq : (r-s)^2 = 0 := by
      have := mark_third r s
      change 2*(r^2+s^2) = (r+s)^2 at h
      rw [h,sub_self,eq_comm,neg_eq_zero] at this
      exact this
    have e : r-s=0 := by by_contra ne; exact pow_ne_zero 2 ne eq
    exact forbidden (Or.inl (congrArg (·^2) (sub_eq_zero.mp e)))

/-- The estimate for two successive fourth-root lifts holding for every
choice of base roots for the four inner options. -/
theorem log_two_step_mean {a b r s : ℂ} (ha : a ≠ 0) (hab : a ≠ b)
    (ra : r^4 = a) (sb : s^4 = b)
    (nextR nextS : ℂ → ℂ)
    (rpow : ∀ t, t^4 = b → (nextR t)^4 = (lifted r t).1)
    (spow : ∀ t, t^4 = b → (nextS t)^4 = (lifted r t).2) :
    fourMean (fun t => fourMean (fun u =>
      log (tripNorm (lifted (nextR t) u).1 (lifted (nextR t) u).2)) (nextS t)) s ≤
      log (tripNorm a b)/4 + (3/2)*1.19 := by
  have phase : (Complex.I*s)^4 = b := by
    rw [mul_pow,show Complex.I^4 = 1 by
      rw [show (4:ℕ)=2*2 by norm_num,pow_mul,Complex.I_sq]; norm_num,sb,one_mul]
  have onestep (t : ℂ) (ht : t^4 = b) :=
    log_step_mean (lifted_admissible hab ra ht).1 (rpow t ht) (spow t ht)
  have m1 := onestep s sb
  have neg4 (t : ℂ) : (-t)^4 = t^4 := by ring
  have m2 := onestep (-s) ((neg4 s).trans sb)
  have m3 := onestep (Complex.I*s) phase
  have m4 := onestep (-(Complex.I*s)) ((neg4 _).trans phase)
  have pre := log_step_mean ha ra sb
  simp only [fourMean,lifted] at m1 m2 m3 m4 pre ⊢
  linarith only [m1,m2,m3,m4,pre]

end StrongRudin.Archimedean
#print axioms StrongRudin.Archimedean.log_two_step_mean
namespace StrongRudin.Archimedean
open Real

/-- Factorization of the expectation for one of the three pairings,
because the two pairs have disjoint sign choices. -/
theorem pair_sign_mean_product (a b c d : ℂ) :
    (Complex.normSq ((a-b)*(c-d)) + Complex.normSq ((a+b)*(c-d)) +
      Complex.normSq ((a-b)*(c+d)) + Complex.normSq ((a+b)*(c+d)))/4 =
      (Complex.normSq a + Complex.normSq b)*(Complex.normSq c + Complex.normSq d) := by
  simp only [map_mul,Complex.normSq_apply,
    Complex.sub_re,Complex.sub_im,Complex.add_re,Complex.add_im]
  ring

private theorem complex_sqrt_distance {z : ℂ} {D : ℝ} (hsq : z^2 = (D:ℂ)) :
    Complex.normSq z = |D| := by
  have n := congrArg (fun u : ℂ => ‖u‖) hsq
  rw [norm_pow, Complex.norm_real, Real.norm_eq_abs, Complex.sq_norm] at n
  exact n

/-- The single disjoint pairing of actual complex minors, after averaging
over four relative sign choices. The distinguished pair carries both
pivot distances; the complementary pair only uses the width bound. -/
theorem det_sign_mean_le
    {x1 x2 x3 x4 R l d1 d2 d3 d4 : ℝ} {z1 z2 z3 z4 : ℂ}
    (x1a : 0 ≤ x1) (x1b : x1 ≤ R) (x2a : 0 ≤ x2) (x2b : x2 ≤ R)
    (x3a : 0 ≤ x3) (x3b : x3 ≤ R) (x4a : 0 ≤ x4) (x4b : x4 ≤ R)
    (h3 : |d3| ≤ l) (h4 : |d4| ≤ l)
    (z1a : z1^2 = (d1:ℂ)) (z2a : z2^2 = (d2:ℂ))
    (z3a : z3^2 = (d3:ℂ)) (z4a : z4^2 = (d4:ℂ)) :
    (Complex.normSq (((x1:ℂ)*z2-(x2:ℂ)*z1)*((x3:ℂ)*z4-(x4:ℂ)*z3)) +
      Complex.normSq (((x1:ℂ)*z2+(x2:ℂ)*z1)*((x3:ℂ)*z4-(x4:ℂ)*z3)) +
      Complex.normSq (((x1:ℂ)*z2-(x2:ℂ)*z1)*((x3:ℂ)*z4+(x4:ℂ)*z3)) +
      Complex.normSq (((x1:ℂ)*z2+(x2:ℂ)*z1)*((x3:ℂ)*z4+(x4:ℂ)*z3)))/4
      ≤ 2*l*R^4*(|d1|+|d2|) := by
  rw [pair_sign_mean_product]
  simp only [Complex.normSq_mul,Complex.normSq_ofReal,
    complex_sqrt_distance z1a,complex_sqrt_distance z2a,
    complex_sqrt_distance z3a,complex_sqrt_distance z4a]
  have hA : x1*x1*|d2| + x2*x2*|d1| ≤ R^2*(|d1|+|d2|) := by
    have b1 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ x1a x1b 2) (abs_nonneg d2)
    have b2 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ x2a x2b 2) (abs_nonneg d1)
    nlinarith only [b1,b2]
  have hB : x3*x3*|d4| + x4*x4*|d3| ≤ 2*l*R^2 := by
    have b3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ x3a x3b 2) (abs_nonneg d4)
    have b4 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ x4a x4b 2) (abs_nonneg d3)
    have c3 := mul_le_mul_of_nonneg_left h3 (sq_nonneg R)
    have c4 := mul_le_mul_of_nonneg_left h4 (sq_nonneg R)
    nlinarith only [b3,b4,c3,c4]
  have u := mul_le_mul hA hB
    (add_nonneg (mul_nonneg (mul_nonneg x3a x3a) (abs_nonneg d4))
       (mul_nonneg (mul_nonneg x4a x4a) (abs_nonneg d3)))
    (mul_nonneg (sq_nonneg R) (add_nonneg (abs_nonneg _) (abs_nonneg _)))
  simpa only [show R^2*(|d1|+|d2|)*(2*l*R^2) = 2*l*R^4*(|d1|+|d2|) by ring] using u

end StrongRudin.Archimedean
#print axioms StrongRudin.Archimedean.det_sign_mean_le
namespace StrongRudin.Archimedean
open Finset
/-- The exact gap multiplicities for five increasing positions are
4,6,6,4 for unordered pairs (each counted twice below). -/
theorem five_pivot_distance_sum {n : Fin 5 → ℝ} (hn : Monotone n) :
    (∑ i : Fin 5, ∑ j : Fin 5, |n i - n j|) ≤ 12*(n 4-n 0) := by
  have expand : ∀ i j : Fin 5, (if i ≤ j then n j - n i else n i - n j) = |n i - n j| := by
    intro i j
    split
    · rw [abs_of_nonpos (sub_nonpos.mpr (hn ‹_›)),neg_sub]
    · rw [abs_of_nonneg (sub_nonneg.mpr (hn (by omega)))]
  simp only [← expand, Fin.sum_univ_succ]
  have E3 : (Fin.succ (2:Fin 4) : Fin 5) = 3 := by decide
  have E4 : (Fin.succ (Fin.succ (2:Fin 3)) : Fin 5) = 4 := by decide
  norm_num [Fin.le_def, Fin.val_natCast]
  try simp only [E3,E4]
  rw [if_neg (show (2:Fin 5) ≠ 0 by decide)]
  have h30 : n 0 ≤ n 1 := hn (by decide)
  have h13 : n 3 ≤ n 4 := hn (by decide)
  linarith

end StrongRudin.Archimedean
#print axioms StrongRudin.Archimedean.five_pivot_distance_sum
namespace StrongRudin.Archimedean
open Finset Real

noncomputable def fmean {ι : Type*} [Fintype ι] (f : ι → ℝ) : ℝ :=
  (∑ i, f i) / Fintype.card ι

theorem fmean_log_le_of_mean_le {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ} {T : ℝ} (Tpos : 0 < T) (fpos : ∀ i, 0 < f i)
    (mean : fmean f ≤ T) : fmean (fun i => log (f i)) ≤ log T := by
  have d : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  have point (i : ι) : log (f i) ≤ log T + (f i)/T - 1 := by
    have z := log_le_sub_one_of_pos (div_pos (fpos i) Tpos)
    rw [log_div (fpos i).ne' Tpos.ne'] at z
    linarith only [z]
  have z := sum_le_sum (s := (Finset.univ : Finset ι)) (fun i _ => point i)
  simp only [sum_sub_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one, div_eq_mul_inv, ← sum_mul] at z
  rw [← div_eq_mul_inv] at z
  have hh := (div_le_iff₀ d).mp mean
  have h : (∑ i, f i)/T ≤ (Fintype.card ι:ℝ) := (div_le_iff₀ Tpos).2 (by simpa [mul_comm] using hh)
  exact (div_le_iff₀ d).mpr (by linarith only [z,h])

private theorem initial_log_coefficient :
    log (12*sqrt (3:ℝ)/5)/2 < 0.72 := by
  rw [log_div (by positivity) (by norm_num),
    log_mul (by norm_num) (by positivity), log_sqrt (by norm_num : (0:ℝ) ≤ 3),
    show (12:ℝ) = 2^2*3 by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
  linarith [log_two_lt_d9,log_three_lt_d9,log_five_gt_d9]

/-- From the initial signed/pivot second moment and the two exact
fourth-root steps to the stated archimedean logarithmic estimate. -/
theorem final_arch_mean_of_initial_squared {ι : Type*} [Fintype ι] [Nonempty ι]
    (a b r s : ι → ℂ) {R L : ℝ} (hr : 0 < R) (hl : 0 < L)
    (anz : ∀ i, a i ≠ 0) (ab : ∀ i, a i ≠ b i)
    (rp : ∀ i, (r i)^4 = a i) (sp : ∀ i, (s i)^4 = b i)
    (nextR nextS : ι → ℂ → ℂ)
    (rp' : ∀ i t, t^4 = b i → (nextR i t)^4 = (lifted (r i) t).1)
    (sp' : ∀ i t, t^4 = b i → (nextS i t)^4 = (lifted (r i) t).2)
    (moment : fmean (fun i => normSquared (a i) (b i)) ≤ (12*sqrt 3/5)*L^2*R^4) :
    fmean (fun i => fourMean (fun t => fourMean (fun u =>
      log (tripNorm (lifted (nextR i t) u).1 (lifted (nextR i t) u).2)) (nextS i t)) (s i)) ≤
      (2*log R + log L + 0.72)/4 + (3/2)*1.19 := by
  have d : 0 < (Fintype.card ι:ℝ) := by exact_mod_cast Fintype.card_pos
  let T := (12*sqrt 3/5)*L^2*R^4
  have Tpos : 0 < T := by dsimp [T]; positivity
  have bound := fmean_log_le_of_mean_le Tpos (fun i => normSquared_pos (Or.inl (anz i))) moment
  have yy := sum_le_sum (s := (univ : Finset ι)) (fun i _ => by
    have w := log_two_step_mean (anz i) (ab i) (rp i) (sp i) (nextR i) (nextS i) (rp' i) (sp' i)
    rw [show log (tripNorm (a i) (b i)) = log (normSquared (a i) (b i))/2 by
      unfold tripNorm; rw [log_sqrt (normSquared_nonneg _ _)]] at w
    exact w)
  simp only [sum_add_distrib, sum_const, card_univ,
    nsmul_eq_mul, div_eq_mul_inv,← sum_mul] at yy
  have logCap : log T / 2 ≤ 2*log R + log L + 0.72 := by
    unfold T
    rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow]
    linarith only [initial_log_coefficient]
  unfold fmean at bound ⊢
  have h := (div_le_iff₀ d).mp bound
  apply (div_le_iff₀ d).mpr
  nlinarith only [yy,h,mul_le_mul_of_nonneg_left logCap d.le]

end StrongRudin.Archimedean
#print axioms StrongRudin.Archimedean.final_arch_mean_of_initial_squared
namespace StrongRudin.Archimedean
open Finset Real
set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem perm_pair_count : ∀ i j x y : Fin 5, i ≠ j →
    ((univ : Finset (Equiv.Perm (Fin 5))).filter (fun σ => (σ i, σ j) = (x,y))).card
      = if x=y then 0 else 6 := by decide +kernel

/-- The pivot/other-index pair is uniform over the twenty ordered distinct
pairs. The condition f x x = 0 lets us sum a full square array. -/
theorem perm_pair_mean {i j : Fin 5} (ij : i ≠ j) {f : Fin 5 → Fin 5 → ℝ}
    (hz : ∀ x, f x x = 0) :
    fmean (fun σ : Equiv.Perm (Fin 5) => f (σ i) (σ j)) =
      (∑ x, ∑ y, f x y)/20 := by
  have e := sum_fiberwise_of_maps_to'
    (s := (univ : Finset (Equiv.Perm (Fin 5))))
    (t := (univ : Finset (Fin 5 × Fin 5))) (g:=fun σ => (σ i,σ j))
    (fun _ _ => mem_univ _) (fun p => f p.1 p.2)
  have hh (p : Fin 5 × Fin 5) (_ : p ∈ (univ : Finset (Fin 5 × Fin 5))) :
      (∑ _σ ∈ (univ : Finset (Equiv.Perm (Fin 5))).filter (fun σ => (σ i,σ j)=p), f p.1 p.2)
        = 6*f p.1 p.2 := by
    obtain ⟨x,y⟩ := p
    rw [sum_const, nsmul_eq_mul, perm_pair_count i j x y ij]
    split <;> rename_i hh
    · subst y; simp only [hz x,mul_zero]
    · norm_num
  rw [sum_congr rfl hh, ← mul_sum, ← Finset.univ_product_univ, Finset.sum_product] at e
  unfold fmean
  rw [← e,Fintype.card_perm]
  norm_num
  ring

private noncomputable def pairMoment (u v a b : ℂ) : ℝ :=
    (Complex.normSq ((u-v)*(a-b)) + Complex.normSq ((u+v)*(a-b)) +
      Complex.normSq ((u-v)*(a+b)) + Complex.normSq ((u+v)*(a+b)))/4

/-- First (label-conditional) signed moment, in an explicit expectation
over the four relative-sign options per pairing. The three terms use the
partitions 01|23, 02|13 and 03|12, precisely the three coordinates. -/
noncomputable def initialPivotMoment (x : Fin 4 → ℝ) (z : Fin 4 → ℂ) : ℝ :=
  let C (i j k l : Fin 4) := pairMoment (x i*z j) (x j*z i) (x k*z l) (x l*z k)
  (C 0 1 2 3 + C 0 2 1 3 + C 0 3 1 2)/sqrt 3

theorem initialPivotMoment_le {x : Fin 4 → ℝ} {z : Fin 4 → ℂ} {d : Fin 4 → ℝ}
    {R L : ℝ} (rootLo : ∀ i, 0 ≤ x i) (rootHi : ∀ i, x i ≤ R)
    (defsq : ∀ i, (z i)^2 = (d i:ℂ)) (dl : ∀ i, |d i| ≤ L) :
    initialPivotMoment x z ≤
      (2*L*R^4) * (3*|d 0|+|d 1|+|d 2|+|d 3|) / sqrt 3 := by
  have C (i j k l : Fin 4) :
      pairMoment (x i*z j) (x j*z i) (x k*z l) (x l*z k)
        ≤ 2*L*R^4*(|d i|+|d j|) :=
    det_sign_mean_le (rootLo i) (rootHi i) (rootLo j) (rootHi j) (rootLo k) (rootHi k)
      (rootLo l) (rootHi l) (dl k) (dl l) (defsq i) (defsq j) (defsq k) (defsq l)
  unfold initialPivotMoment
  apply (div_le_div_iff_of_pos_right (sqrt_pos.2 (by norm_num : (0:ℝ)<3))).mpr
  dsimp only
  nlinarith only [C 0 1 2 3,C 0 2 1 3,C 0 3 1 2]

end StrongRudin.Archimedean
#print axioms StrongRudin.Archimedean.perm_pair_mean
#print axioms StrongRudin.Archimedean.initialPivotMoment_le
namespace StrongRudin.Archimedean
open Finset Real
private theorem fmean_add {ι : Type*} [Fintype ι] (f g : ι → ℝ) :
    fmean (fun i => f i+g i) = fmean f + fmean g := by
  simp only [fmean,sum_add_distrib,add_div]

private theorem fmean_mul {ι : Type*} [Fintype ι] (c : ℝ) (f : ι → ℝ) :
    fmean (fun i => c*f i) = c*fmean f := by
  simp only [fmean,← mul_sum,mul_div_assoc]

private theorem fmean_mono {ι : Type*} [Fintype ι] (f g : ι → ℝ) (h : ∀ i, f i ≤ g i) :
    fmean f ≤ fmean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

def labelSlot (i : Fin 4) : Fin 5 := ⟨i.val, by have := i.isLt; omega⟩

/-- Exact average over all 5! labelings, using the fair relative-sign
expectations for the three minor products. No assumptions about the pivot
distribution or moments remain. -/
theorem actual_initial_pivot_moment_bound (n : Fin 5 → ℝ) (hn : Monotone n)
    (x : Fin 5 → ℝ) {R : ℝ} (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ R)
    (z : Equiv.Perm (Fin 5) → Fin 4 → ℂ)
    (hz : ∀ σ i, (z σ i)^2 = ((n (σ 4) - n (σ (labelSlot i)):ℝ):ℂ)) :
    fmean (fun σ => initialPivotMoment (fun i => x (σ (labelSlot i))) (z σ)) ≤
      (12*sqrt 3/5)*(n 4-n 0)^2*R^4 := by
  let L := n 4-n 0
  let M := 2*L*R^4 / sqrt (3:ℝ)
  let d (i : Fin 4) (σ : Equiv.Perm (Fin 5)) := |n (σ 4) - n (σ (labelSlot i))|
  have lp : 0 ≤ L := sub_nonneg.2 (hn (by decide))
  have mp : 0 ≤ M := by dsimp [M]; positivity
  have each (i j : Fin 5) : |n i - n j| ≤ L := by
    have a : n 0 ≤ n i := hn (Fin.zero_le i)
    have b : n 0 ≤ n j := hn (Fin.zero_le j)
    have c : n i ≤ n 4 := hn (by omega)
    have d : n j ≤ n 4 := hn (by omega)
    apply abs_le.mpr
    dsimp [L]
    constructor <;> linarith
  have rows (σ : Equiv.Perm (Fin 5)) :
      initialPivotMoment (fun i => x (σ (labelSlot i))) (z σ) ≤
        M*(3*d 0 σ + d 1 σ + d 2 σ + d 3 σ) := by
    have hh := initialPivotMoment_le (x := fun i => x (σ (labelSlot i))) (z := z σ)
        (d := fun i => n (σ 4) - n (σ (labelSlot i))) (R := R) (L := L)
        (fun i => hlo _) (fun i => hhi _) (hz σ) (fun i => each _ _)
    dsimp [d,M]
    simpa only [div_mul_eq_mul_div] using hh
  have h := fmean_mono _ _ rows
  simp only [fmean_mul,fmean_add] at h
  have mean (i : Fin 4) : fmean (d i) ≤ (3/5)*L := by
    have ni : (4:Fin 5) ≠ labelSlot i := by
      intro e
      have := congrArg Fin.val e
      have := i.isLt
      change 4 = i.val at ‹(4:Fin 5).val = (labelSlot i).val›
      omega
    rw [show fmean (d i) = (∑ j : Fin 5, ∑ k : Fin 5, |n j-n k|)/20 from
      perm_pair_mean (f := fun j k => |n j-n k|) ni (fun x => by rw [sub_self,abs_zero])]
    have hh := five_pivot_distance_sum hn
    linarith only [hh]
  have hcap := mul_le_mul_of_nonneg_left
    (show 3*fmean (d 0) + fmean (d 1) + fmean (d 2) + fmean (d 3) ≤ 6*((3/5)*L) by
      linarith only [mean 0,mean 1,mean 2,mean 3]) mp
  apply h.trans (hcap.trans_eq ?_)
  change M*(6*(3/5*L)) = (12*sqrt 3/5)*L^2*R^4
  unfold M
  have hs : 0 < sqrt (3:ℝ) := sqrt_pos.2 (by norm_num)
  field_simp
  nlinarith only [congrArg (fun v : ℝ => 12*v*L^2*R^4) (sq_sqrt (by norm_num : (0:ℝ) ≤ 3))]

end StrongRudin.Archimedean
#print axioms StrongRudin.Archimedean.actual_initial_pivot_moment_bound
namespace StrongRudin.Archimedean
open Finset Real
private def relatives (e : Fin 4 → Bool) (i j k l : Fin 4) : Bool × Bool :=
  (decide (e i=e j),decide (e k=e l))

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem relatives_count : ∀ (i j k l : Fin 4), i ≠ j → i ≠ k → i ≠ l →
    j ≠ k → j ≠ l → k ≠ l → ∀ p : Bool × Bool,
    ((univ : Finset (Fin 4 → Bool)).filter (fun e => relatives e i j k l = p)).card = 4 := by
  decide +kernel

noncomputable def signedMinor (x : Fin 4 → ℝ) (z : Fin 4 → ℂ) (e : Fin 4 → Bool)
    (i j : Fin 4) : ℂ :=
      (if e i then (x i:ℂ) else -(x i:ℂ))*z j - (if e j then (x j:ℂ) else -(x j:ℂ))*z i

private theorem normSq_signedMinor (x : Fin 4 → ℝ) (z : Fin 4 → ℂ) (e : Fin 4 → Bool)
    (i j : Fin 4) :
    Complex.normSq (signedMinor x z e i j) =
      Complex.normSq (if e i=e j then (x i:ℂ)*z j-(x j:ℂ)*z i else (x i:ℂ)*z j+(x j:ℂ)*z i) := by
  cases hi : e i <;> cases hj : e j
  · simp only [signedMinor,hi,hj,Bool.false_eq_true,ite_false,neg_mul,sub_neg_eq_add,ite_true]
    rw [show -((x i:ℂ)*z j)+(x j:ℂ)*z i = -((x i:ℂ)*z j-(x j:ℂ)*z i) by ring]
    exact Complex.normSq_neg _
  · simp only [signedMinor,hi,hj,Bool.false_eq_true,ite_false,neg_mul,ite_true]
    rw [show -((x i:ℂ)*z j)-(x j:ℂ)*z i = -((x i:ℂ)*z j+(x j:ℂ)*z i) by ring]
    exact Complex.normSq_neg _
  · simp [signedMinor,hi,hj]
  · simp [signedMinor,hi,hj]

private theorem one_pair_exact_sign_average
    (x : Fin 4 → ℝ) (z : Fin 4 → ℂ) {i j k l : Fin 4}
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    (∑ e : Fin 4 → Bool, Complex.normSq (signedMinor x z e i j * signedMinor x z e k l))/16 =
      pairMoment (x i*z j) (x j*z i) (x k*z l) (x l*z k) := by
  let f (p : Bool × Bool) := Complex.normSq
    ((if p.1 then (x i:ℂ)*z j-(x j:ℂ)*z i else (x i:ℂ)*z j+(x j:ℂ)*z i) *
      (if p.2 then (x k:ℂ)*z l-(x l:ℂ)*z k else (x k:ℂ)*z l+(x l:ℂ)*z k))
  have row (e : Fin 4 → Bool) :
      Complex.normSq (signedMinor x z e i j * signedMinor x z e k l) = f (relatives e i j k l) := by
    simp only [f,relatives,decide_eq_true_eq,map_mul,normSq_signedMinor]
  simp_rw [row]
  have e := sum_fiberwise_of_maps_to' (s:= (univ : Finset (Fin 4 → Bool)))
    (t := (univ : Finset (Bool × Bool))) (g := fun e => relatives e i j k l) (fun _ _ => mem_univ _) f
  have h (p : Bool × Bool) (_ : p ∈ (univ : Finset (Bool × Bool))) :
      (∑ _t ∈ (univ : Finset (Fin 4 → Bool)).filter (fun e => relatives e i j k l = p), f p)
        = 4*f p := by
    rw [sum_const,nsmul_eq_mul,relatives_count i j k l ij ik il jk jl kl]
    norm_num
  rw [← e, sum_congr rfl h, ← mul_sum, ← univ_product_univ, sum_product]
  have hu : (univ : Finset Bool) = {false,true} := by decide
  simp only [hu,sum_insert (show false ∉ ({true} : Finset Bool) by decide),sum_singleton,
    f, pairMoment, Bool.false_eq_true,ite_false,ite_true]
  ring

/-- The signed first two Plücker coordinates. -/
noncomputable def initialPair (x : Fin 4 → ℝ) (z : Fin 4 → ℂ) (e : Fin 4 → Bool) : ℂ × ℂ :=
    (signedMinor x z e 0 1*signedMinor x z e 2 3,
     signedMinor x z e 0 2*signedMinor x z e 1 3)

theorem initialPair_third (x : Fin 4 → ℝ) (z : Fin 4 → ℂ) (e : Fin 4 → Bool) :
    (initialPair x z e).2 - (initialPair x z e).1 =
      signedMinor x z e 0 3*signedMinor x z e 1 2 := by
  unfold initialPair signedMinor
  dsimp only
  ring

theorem initialPhase_exact_expectation (x : Fin 4 → ℝ) (z : Fin 4 → ℂ) :
    fmean (fun e : Fin 4 → Bool => normSquared (initialPair x z e).1 (initialPair x z e).2) =
      initialPivotMoment x z := by
  have one := one_pair_exact_sign_average x z (i:=0) (j:=1) (k:=2) (l:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have two := one_pair_exact_sign_average x z (i:=0) (j:=2) (k:=1) (l:=3)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  have three := one_pair_exact_sign_average x z (i:=0) (j:=3) (k:=1) (l:=2)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold fmean normSquared initialPivotMoment
  simp only [initialPair_third]
  simp only [initialPair,Fintype.card_fun,Fintype.card_bool,Fintype.card_fin] at *
  norm_num at *
  simp only [div_eq_mul_inv,sum_add_distrib,← sum_mul,add_mul] at ⊢ one two three
  linear_combination (√(3:ℝ))⁻¹*one + (√(3:ℝ))⁻¹*two + (√(3:ℝ))⁻¹*three

end StrongRudin.Archimedean
#print axioms StrongRudin.Archimedean.initialPhase_exact_expectation
namespace StrongRudin.Archimedean
open Finset Real

private theorem fmean_product {α β : Type*} [Fintype α] [Fintype β] (f : α × β → ℝ) :
    fmean f = fmean (fun a => fmean (fun b => f (a,b))) := by
  simp only [fmean,Fintype.sum_prod_type,Fintype.card_prod,Nat.cast_mul,
    div_eq_mul_inv,← sum_mul]
  ring

/-- Initial second moment for the full joint space of labelings and signs. -/
theorem signed_initial_moment_bound (n : Fin 5 → ℝ) (hn : Monotone n)
    (x : Fin 5 → ℝ) {R : ℝ} (hlo : ∀ i, 0 ≤ x i) (hhi : ∀ i, x i ≤ R)
    (z : Equiv.Perm (Fin 5) → Fin 4 → ℂ)
    (hz : ∀ σ i, (z σ i)^2 = ((n (σ 4) - n (σ (labelSlot i)):ℝ):ℂ)) :
    fmean (fun u : Equiv.Perm (Fin 5) × (Fin 4 → Bool) =>
      normSquared (initialPair (fun i => x (u.1 (labelSlot i))) (z u.1) u.2).1
        (initialPair (fun i => x (u.1 (labelSlot i))) (z u.1) u.2).2) ≤
      (12*sqrt 3/5)*(n 4-n 0)^2*R^4 := by
  rw [fmean_product]
  simp_rw [initialPhase_exact_expectation]
  exact actual_initial_pivot_moment_bound n hn x hlo hhi z hz

private theorem signedMinor_nonzero {n : Fin 5 → ℝ} (hn : StrictMono n)
    {x : Fin 5 → ℝ} (hx : ∀ i, 0 < x i) {a q : ℝ}
    (hroot : ∀ i, (x i)^2 = a+q*n i)
    (σ : Equiv.Perm (Fin 5)) (z : Fin 4 → ℂ)
    (hz : ∀ i, (z i)^2 = ((n (σ 4) - n (σ (labelSlot i)):ℝ):ℂ))
    (e : Fin 4 → Bool) {i j : Fin 4} (ij : i ≠ j) :
    signedMinor (fun i => x (σ (labelSlot i))) z e i j ≠ 0 := by
  let y (i : Fin 4) := if e i then (x (σ (labelSlot i)):ℂ) else -(x (σ (labelSlot i)):ℂ)
  let d (i : Fin 4) : ℂ := ((n (σ 4) - n (σ (labelSlot i)):ℝ):ℂ)
  let b : ℂ := x (σ 4)
  have ysq (i : Fin 4) : (y i)^2 = b^2-(q:ℂ)*d i := by
    have hh : (x (σ (labelSlot i)))^2 = (x (σ 4))^2-q*(n (σ 4)-n (σ (labelSlot i))) := by
      rw [hroot,hroot]; ring
    have hc : (x (σ (labelSlot i)):ℂ)^2 = (x (σ 4):ℂ)^2-(q:ℂ)*
         ((n (σ 4)-n (σ (labelSlot i)):ℝ):ℂ) := by exact_mod_cast hh
    unfold y; split <;> simpa only [neg_sq] using hc
  have dn : d j - d i ≠ 0 := by
    intro sn
    have p : n (σ (labelSlot i)) = n (σ (labelSlot j)) := by
      have h7 : n (σ 4)-n (σ (labelSlot j)) = n (σ 4)-n (σ (labelSlot i)) := by
        have hh := sub_eq_zero.mp sn
        dsimp [d] at hh
        exact_mod_cast hh
      linarith only [h7]
    apply ij
    apply Fin.ext
    have q := σ.injective (hn.injective p)
    exact congrArg (fun i : Fin 5 => i.val) q
  have bn : b ≠ 0 := by
    dsimp [b]; exact_mod_cast (hx (σ 4)).ne'
  have eq : (y i*z j-y j*z i)*(y i*z j+y j*z i) = b^2*(d j-d i) := by
    calc
      _ = (y i)^2*(z j)^2-(y j)^2*(z i)^2 := by ring
      _ = _ := by rw [ysq i,ysq j,hz i,hz j]; change
                    (b^2-(q:ℂ)*d i)*d j-(b^2-(q:ℂ)*d j)*d i = _
                  ring
  intro h
  change y i*z j-y j*z i = 0 at h
  rw [h,zero_mul] at eq
  exact mul_ne_zero (pow_ne_zero 2 bn) dn eq.symm

theorem actual_initialPair_admissible {n : Fin 5 → ℝ} (hn : StrictMono n)
    {x : Fin 5 → ℝ} (hx : ∀ i, 0 < x i) {a q : ℝ}
    (hroot : ∀ i, (x i)^2 = a+q*n i)
    (σ : Equiv.Perm (Fin 5)) (z : Fin 4 → ℂ)
    (hz : ∀ i, (z i)^2 = ((n (σ 4) - n (σ (labelSlot i)):ℝ):ℂ))
    (e : Fin 4 → Bool) :
    (initialPair (fun i => x (σ (labelSlot i))) z e).1 ≠ 0 ∧
    (initialPair (fun i => x (σ (labelSlot i))) z e).2 ≠ 0 ∧
    (initialPair (fun i => x (σ (labelSlot i))) z e).1 ≠
      (initialPair (fun i => x (σ (labelSlot i))) z e).2 := by
  have mn {i j : Fin 4} (ij : i ≠ j) :
      signedMinor (fun i => x (σ (labelSlot i))) z e i j ≠ 0 :=
    signedMinor_nonzero hn hx hroot σ z hz e ij
  refine ⟨mul_ne_zero (mn (i:=0) (j:=1) (by decide)) (mn (i:=2) (j:=3) (by decide)),
    mul_ne_zero (mn (i:=0) (j:=2) (by decide)) (mn (i:=1) (j:=3) (by decide)),?_⟩
  intro h
  have z3 := initialPair_third (fun i => x (σ (labelSlot i))) z e
  rw [h,sub_self] at z3
  exact mul_ne_zero (mn (i:=0) (j:=3) (by decide)) (mn (i:=1) (j:=2) (by decide)) z3.symm

end StrongRudin.Archimedean
#print axioms StrongRudin.Archimedean.signed_initial_moment_bound
#print axioms StrongRudin.Archimedean.actual_initialPair_admissible
namespace StrongRudin.Archimedean
open Real
abbrev InitialChoice := Equiv.Perm (Fin 5) × (Fin 4 → Bool)

noncomputable def firstCoords (x : Fin 5 → ℝ) (z : Equiv.Perm (Fin 5) → Fin 4 → ℂ)
    (u : InitialChoice) : ℂ × ℂ :=
  initialPair (fun i => x (u.1 (labelSlot i))) (z u.1) u.2

noncomputable def finalMean (s : InitialChoice → ℂ) (nextR nextS : InitialChoice → ℂ → ℂ) : ℝ :=
    fmean (fun i => fourMean (fun t => fourMean (fun u =>
      log (tripNorm (lifted (nextR i t) u).1 (lifted (nextR i t) u).2)) (nextS i t)) (s i))

/-- The archimedean estimate on the actual five roots, uniformly over every
choice of reference square/fourth roots. There are no extra inequalities
about the initial metric, signs, sampling weights or growth of the norm. -/
theorem actual_five_archimedean (n : Fin 5 → ℝ) (hn : StrictMono n)
    (x : Fin 5 → ℝ) (hx : ∀ i, 0 < x i) (xm : Monotone x) {a q : ℝ}
    (hroot : ∀ i, (x i)^2 = a+q*n i)
    (z : Equiv.Perm (Fin 5) → Fin 4 → ℂ)
    (hz : ∀ σ i, (z σ i)^2 = ((n (σ 4) - n (σ (labelSlot i)):ℝ):ℂ))
    (r s : InitialChoice → ℂ) (rp : ∀ i, (r i)^4 = (firstCoords x z i).1)
    (sp : ∀ i, (s i)^4 = (firstCoords x z i).2)
    (nextR nextS : InitialChoice → ℂ → ℂ)
    (rp' : ∀ i t, t^4 = (firstCoords x z i).2 → (nextR i t)^4 = (lifted (r i) t).1)
    (sp' : ∀ i t, t^4 = (firstCoords x z i).2 → (nextS i t)^4 = (lifted (r i) t).2) :
    finalMean s nextR nextS ≤
      (2*log (x 4) + log (n 4-n 0) + 0.72)/4 + (3/2)*1.19 := by
  have ad (u : InitialChoice) := actual_initialPair_admissible hn hx hroot u.1 (z u.1) (hz u.1) u.2
  have hi (i : Fin 5) : x i ≤ x 4 := xm (by omega)
  unfold finalMean
  exact final_arch_mean_of_initial_squared (fun u => (firstCoords x z u).1)
    (fun u => (firstCoords x z u).2) r s (hx 4) (sub_pos.2 (hn (by decide)))
    (fun u => (ad u).1) (fun u => (ad u).2.2) rp sp nextR nextS rp' sp'
    (signed_initial_moment_bound n hn.monotone x (fun i => (hx i).le) hi z hz)

end StrongRudin.Archimedean
#print axioms StrongRudin.Archimedean.actual_five_archimedean
namespace StrongRudin.Archimedean
open Real

private noncomputable def referenceRoot (k : ℕ) (z : ℂ) : ℂ := z^((1:ℂ)/k)

private theorem referenceRoot_pow {k : ℕ} (hk : k ≠ 0) (z : ℂ) :
    (referenceRoot k z)^k=z := by
  unfold referenceRoot
  rw [← Complex.cpow_nat_mul]
  have hk' : (k:ℂ) ≠ 0 := by exact_mod_cast hk
  rw [show (k:ℂ)*(1/k) = (1:ℂ) by field_simp, Complex.cpow_one]

noncomputable def canonicalFinalMean (n x : Fin 5 → ℝ) : ℝ :=
  let z (σ : Equiv.Perm (Fin 5)) (i : Fin 4) :=
    referenceRoot 2 ((n (σ 4) - n (σ (labelSlot i)):ℝ):ℂ)
  let r (u : InitialChoice) := referenceRoot 4 (firstCoords x z u).1
  let s (u : InitialChoice) := referenceRoot 4 (firstCoords x z u).2
  let nextR (u : InitialChoice) (t : ℂ) := referenceRoot 4 (lifted (r u) t).1
  let nextS (u : InitialChoice) (t : ℂ) := referenceRoot 4 (lifted (r u) t).2
  finalMean s nextR nextS

theorem canonical_arch_mean (n : Fin 5 → ℝ) (hn : StrictMono n)
    (x : Fin 5 → ℝ) (hx : ∀ i, 0 < x i) (xm : Monotone x) {a q : ℝ}
    (hroot : ∀ i, (x i)^2 = a+q*n i) :
    canonicalFinalMean n x ≤ (2*log (x 4)+log (n 4-n 0)+0.72)/4 + (3/2)*1.19 := by
  unfold canonicalFinalMean
  apply actual_five_archimedean n hn x hx xm hroot
  all_goals intros; apply referenceRoot_pow; decide

end StrongRudin.Archimedean

namespace StrongRudin
open Real StrongRudin.Archimedean

/-- The canonical actual archimedean mean for the five-hit adapter. -/
noncomputable def fiveWindowArchimedeanMean (q a : ℤ) (n : Fin 5 → ℕ) : ℝ :=
  canonicalFinalMean (fun i => n i) (fun i => sqrt ((a:ℝ)+q*(n i:ℝ)))

theorem Short.five_window_archimedean {N K : ℕ} {q a : ℤ}
    (h : Short N K q a) (n : Fin 5 → ℕ) (hn : StrictMono n) (npos : 1 ≤ n 0) :
    fiveWindowArchimedeanMean q a n ≤
      (2*progressionLogRoot q a (n 4)+fiveLogSpan n+0.72)/4 + (3/2)*1.19 := by
  obtain ⟨b,hb⟩ := h.start
  have ha : 0 ≤ (a:ℝ) := by exact_mod_cast (hb.symm ▸ mul_self_nonneg b)
  have hq : 0 < (q:ℝ) := by exact_mod_cast h.positive
  have nr (i : Fin 5) : 0 < (n i:ℝ) := by
    exact_mod_cast (npos.trans (hn.monotone (Fin.zero_le i)))
  have hp (i : Fin 5) : 0 < (a:ℝ)+q*(n i:ℝ) :=
    add_pos_of_nonneg_of_pos ha (mul_pos hq (nr i))
  have mono : StrictMono (fun i : Fin 5 => (n i:ℝ)) := by
    intro i j hij
    change (n i:ℝ) < (n j:ℝ)
    exact_mod_cast hn hij
  have hM : log (sqrt ((a:ℝ)+q*(n 4:ℝ))) = progressionLogRoot q a (n 4) := log_sqrt (hp 4).le
  unfold fiveWindowArchimedeanMean fiveLogSpan
  rw [← hM]
  apply canonical_arch_mean _ mono _ (fun i => sqrt_pos.2 (hp i))
  · intro i j le
    exact sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonneg_left (mono.monotone le) hq.le) _)
  · exact fun i => sq_sqrt (hp i).le

end StrongRudin
#print axioms StrongRudin.Short.five_window_archimedean
