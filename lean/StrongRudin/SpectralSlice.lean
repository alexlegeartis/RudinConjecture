import StrongRudin.FlagBalance
import StrongRudin.Archimedean
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp

namespace StrongRudin.SpectralSlice
open Real Finset

noncomputable def T : ℝ := 9/5
noncomputable def qfreq : ℝ := 5/9
noncomputable def ell : ℝ := 4/9
noncomputable def S : ℝ := log (4/3)/4

noncomputable def orderTwo (u : ℝ) : ℕ := if 1 ≤ u ∧ u < T then 2 else 0

theorem ell_eq : ell = 1-1/T := by norm_num [ell,T]
theorem qfreq_eq : qfreq = 1/T := by norm_num [qfreq,T]
theorem band_mass : (2:ℝ)*(1-1/T) = 2*ell := by norm_num [T,ell]

/-- A Frobenius orbit has at most one active slot. In particular no
cross-slot scalar contact contributes to K₊ on this interval. -/
theorem isolated_band {p : ℕ} (hp : 2 ≤ p) {k : ℕ} (hk : 1 ≤ k)
    {u : ℝ} (hu : 1 ≤ u) :
    T ≤ (p:ℝ)^k*u := by
  have hpr : (2:ℝ) ≤ p := by exact_mod_cast hp
  have h1 : (1:ℝ) ≤ p := by linarith
  have hb : (2:ℝ) ≤ (p:ℝ)^k := hpr.trans (by
    simpa only [pow_one] using pow_le_pow_right₀ h1 hk)
  have cc : (2:ℝ) ≤ (2:ℝ)*u := by linarith
  exact (by norm_num [T] : T ≤ 2).trans (cc.trans (mul_le_mul_of_nonneg_right hb (by linarith)))

theorem isolated_active {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) {u : ℝ} (hu : 1 ≤ u) :
    orderTwo ((p:ℝ)^k*u) = 0 :=
  if_neg (fun ha => ha.2.not_ge (isolated_band hp hk hu))

/-- Scalar contact term in Equation (3.11), after inversion, vanishes for
all prime powers, including p=2 and at the endpoint 9/5. -/
theorem reciprocal_contact_zero {p k : ℕ} (hp : 2 ≤ p) (hk : 1 ≤ k) :
    max (((p:ℝ)^k)⁻¹ - qfreq) 0 = 0 := by
  have hb : (p:ℝ)^k ≥ T := by simpa using isolated_band hp hk (u := 1) (by norm_num)
  have hi : ((p:ℝ)^k)⁻¹ ≤ T⁻¹ :=
    inv_anti₀ (by norm_num [T]) hb
  rw [qfreq_eq]
  exact max_eq_right (by simpa [one_div] using sub_nonpos.mpr hi)

/-- The same marked interval written in reciprocal frequency. The
half-open endpoint reverses; endpoints have zero mass in the integral. -/
theorem reciprocal_band {u : ℝ} (hu : 0 < u) :
    (1 ≤ u ∧ u < T) ↔ (qfreq < u⁻¹ ∧ u⁻¹ ≤ 1) := by
  have hT : 0 < T := by norm_num [T]
  rw [qfreq_eq,one_div]
  constructor
  · rintro ⟨lo,hi⟩
    exact ⟨inv_strictAnti₀ hu hi, by simpa using inv_anti₀ (by norm_num : (0:ℝ)<1) lo⟩
  · rintro ⟨lo,hi⟩
    have Hu := inv_pos.2 hu
    have Ht := inv_pos.2 hT
    refine ⟨?_,?_⟩
    · have i := inv_anti₀ Hu hi
      simpa using i
    · have i := inv_strictAnti₀ Ht lo
      simpa using i

noncomputable def I₂ (c d x : ℝ) := min x (min d (2*c-x))
noncomputable def reciprocalI₂ (c d w s : ℝ) := min w (min (d*s) (2*c*s-w))
noncomputable def activeWeight (p : ℕ) (c : ℝ) : ℝ :=
  if p ≠ 2 ∧ log p < c then (5/7)*c else 0

/-- Pointwise exact change of variables for the order-two contribution.
After including the Jacobian ds = −du/u², the reciprocal integrand
equals reciprocalI₂ c d w s / s. -/
theorem reciprocal_kernel {s : ℝ} (hs : 0 < s) (c d w : ℝ) :
    s*I₂ c d (s⁻¹*w) = reciprocalI₂ c d w s := by
  have f (a b : ℝ) : s * min a b = min (s*a) (s*b) := by
    rcases le_total a b with h|h
    · rw [min_eq_left h,min_eq_left (mul_le_mul_of_nonneg_left h hs.le)]
    · rw [min_eq_right h,min_eq_right (mul_le_mul_of_nonneg_left h hs.le)]
  unfold I₂ reciprocalI₂
  rw [f,f]
  have a : s*(s⁻¹*w) = w := by field_simp
  have b : s*(2*c-s⁻¹*w) = 2*c*s-w := by rw [mul_sub,a]; ring
  rw [a,b,mul_comm s d]

theorem reciprocal_kernel_div {s : ℝ} (hs : 0 < s) (c d w : ℝ) :
    I₂ c d (s⁻¹*w) = reciprocalI₂ c d w s/s :=
  (eq_div_iff hs.ne').2 (by rw [mul_comm,reciprocal_kernel hs])

theorem inactive_kernel {c d u : ℝ} (hc : 0 ≤ c) : I₂ c d (u*0) = min 0 d := by
  unfold I₂
  rw [mul_zero,sub_zero,← min_assoc,min_comm (0:ℝ) d,min_assoc,
    min_eq_left (by positivity : (0:ℝ) ≤ 2*c),min_comm]

theorem kernel_min_le_scaled_contact (c d x : ℝ) : I₂ c d x ≤ c := by
  by_cases h : x ≤ c
  · exact (min_le_left _ _).trans h
  · have h' : 2*c-x ≤ c := by linarith
    exact ((min_le_right _ _).trans (min_le_right _ _)).trans h'

/-- Factors of the interval kernel after clipping. These are the only
three primitives required in the paper's integral. -/
theorem kernel_split {c d x : ℝ} (h : d ≤ c) :
    I₂ c d x = if x ≤ d then x else if x ≤ 2*c-d then d else 2*c-x := by
  unfold I₂
  split_ifs with h₁ h₂
  · rw [min_eq_left (show d ≤ 2*c-x by linarith),min_eq_left h₁]
  · rw [min_eq_left (show d ≤ 2*c-x by linarith),min_eq_right (by linarith : d ≤ x)]
  · rw [min_eq_right (show 2*c-x ≤ d by linarith),
      min_eq_right (by linarith : 2*c-x ≤ x)]

end StrongRudin.SpectralSlice
#print axioms StrongRudin.SpectralSlice.isolated_active
#print axioms StrongRudin.SpectralSlice.reciprocal_contact_zero
#print axioms StrongRudin.SpectralSlice.reciprocal_kernel_div
#print axioms StrongRudin.SpectralSlice.kernel_split
namespace StrongRudin.SpectralSlice
open Real Finset

noncomputable def Flog (t : ℝ) := t*log t

/-- Reflection form on the full reciprocal square [5/9,1]², with the
worst admissible (+) sign as in (3.11). -/
noncomputable def reflectDiff : ℝ := Flog 2 - 2*Flog (1+qfreq) + Flog (2*qfreq)

/-- Twice the order-one interval constant, divided back by the interval
mass ell. Here Gamma is Euler's constant plus log(2*pi). The prime
contacts are zero by reciprocal_contact_zero. -/
noncomputable def correction (Gamma : ℝ) : ℝ :=
  -Gamma + (-Flog qfreq - Flog ell + reflectDiff/2)/ell

/-- The published correction (3.11) can be simplified before estimating
any logs; cancellation removes the log(5/9) terms completely. -/
theorem correction_exact (Gamma : ℝ) :
    correction Gamma = -Gamma + (7/2:ℝ)*log (9/7) + log (9/4) := by
  unfold correction reflectDiff Flog ell qfreq
  rw [log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (5/9:ℝ) ≠ 0)]
  rw [show (1:ℝ)+5/9 = 2*(7/9) by norm_num,
    log_mul (by norm_num : (2:ℝ) ≠ 0) (by norm_num : (7/9:ℝ) ≠ 0),
    show (9/7:ℝ) = 1/(7/9) by norm_num,
    show (9/4:ℝ) = 1/(4/9) by norm_num,
    one_div,one_div,log_inv,log_inv]
  ring

noncomputable def totalFlagMass (flags : Fin 3 → ℝ) := ∑ i, flags i

/-- After grouping all places by the three rational targets. The single
mark is disjoint from the targets. It contributes 2ell spread uniformly
over degree conjugates; Galois transitivity is needed only to identify
the input degree. -/
def StableOneMark (flags : Fin 3 → ℝ) (degree : ℕ) : Prop :=
  (∀ i, 2*flags i ≤ totalFlagMass flags+2*ell) ∧
    2*(2*ell/(degree:ℝ)) ≤ totalFlagMass flags+2*ell

theorem stable_nonrational {flags : Fin 3 → ℝ} {deg : ℕ} (deg2 : 2 ≤ deg)
    (pos : ∀ i, 0 ≤ flags i)
    (noHeavy : ∀ i, ¬ totalFlagMass flags+2*ell < 2*flags i) :
    StableOneMark flags deg := by
  refine ⟨fun i => le_of_not_gt (noHeavy i),?_⟩
  have hn : (2:ℝ) ≤ deg := by exact_mod_cast deg2
  have hp : 0 < (deg:ℝ) := by linarith
  have hl : 0 ≤ ell := by norm_num [ell]
  have hM : 0 ≤ totalFlagMass flags := sum_nonneg (fun i _ => pos i)
  have le : 2*ell/(deg:ℝ) ≤ ell :=
    (div_le_iff₀ hp).2 (by nlinarith only [hn,hl,mul_le_mul_of_nonneg_left hn hl])
  linarith only [hM,le]

theorem stable_rational_active {flags : Fin 3 → ℝ}
    (active : (5/7:ℝ)*(2*log 3) ≤ totalFlagMass flags)
    (noHeavy : ∀ i, ¬ totalFlagMass flags+2*ell < 2*flags i) :
    StableOneMark flags 1 := by
  refine ⟨fun i => le_of_not_gt (noHeavy i),?_⟩
  have p := rational_mark_balance active
  change 2*(1-1/T) < totalFlagMass flags at p
  rw [← ell_eq] at p
  norm_num
  linarith only [p]

/-- Theorem 2.1 gives the bound for the actual local gains after
weight charges. The isolated order-two instance of Lemma 2.4 supplies
the first inequality, with no scalar contact across frequencies.
This is deliberately a lemma with those external inputs, not an axiom
that an arbitrary list of contact numbers is realized by a number field. -/
theorem global_stable_slice {P : Type*} [Fintype P] (mass : P → ℝ) (w : P → ℝ)
    (kernelArea localGain : P → ℝ) {h Gamma : ℝ}
    (mass_nonneg : ∀ v, 0 ≤ mass v)
    (isolated_layer_2_4 : ∀ v, kernelArea v ≤ localGain v)
    (stable_theorem_2_1 :
      (∑ v, mass v * (localGain v - S*w v)) ≤ ell*(2*h + correction Gamma))
    (constant : correction Gamma ≤ -0.7) :
    (∑ v, mass v * ((kernelArea v - S*w v)/ell)) ≤ 2*h - 0.7 := by
  have ep : 0 < ell := by norm_num [ell]
  simp only [← mul_div_assoc]
  rw [show (∑ v, mass v*(kernelArea v-S*w v)/ell) =
      (∑ v, mass v*(kernelArea v-S*w v))/ell by
    simp only [div_eq_mul_inv,← sum_mul]]
  apply (div_le_iff₀ ep).2
  have k := sum_le_sum (s := (univ : Finset P)) (fun v _ =>
    mul_le_mul_of_nonneg_left (sub_le_sub_right (isolated_layer_2_4 v) (S*w v)) (mass_nonneg v))
  have c := mul_le_mul_of_nonneg_left constant ep.le
  linarith only [k,stable_theorem_2_1,c]

end StrongRudin.SpectralSlice
#print axioms StrongRudin.SpectralSlice.correction_exact
#print axioms StrongRudin.SpectralSlice.stable_nonrational
#print axioms StrongRudin.SpectralSlice.stable_rational_active
#print axioms StrongRudin.SpectralSlice.global_stable_slice
namespace StrongRudin.SpectralSlice
open Real Finset

/-- Complete routing for a single nonexceptional mark after grouping its
targets. The unstable target branch uses the existing heavy_flag lemma
and does not apply the stable external spectral theorem. -/
theorem single_mark_from_stable_or_heavy (contacts : Fin 3 → ℝ) {degree : ℕ}
    {h gain : ℝ}
    (degree_pos : 0 < degree)
    (cont_nonneg : ∀ i, 0 ≤ contacts i)
    (contact_geometry : ∀ i, contacts i ≤ h+S)
    (payoff_cap : gain ≤ ∑ i, contacts i)
    (rational_stop : degree = 1 →
      ((5/7:ℝ)*(2*log 3) ≤ totalFlagMass (fun i => (5/7)*contacts i)) ∨
        ((log 12)/2 ≤ 2*h ∧ gain ≤ 0))
    (stable_bound : StableOneMark (fun i => (5/7)*contacts i) degree →
      gain ≤ 2*h-0.7) : gain ≤ 2*h-0.7 := by
  let flags (i : Fin 3) := (5/7:ℝ)*contacts i
  have eq : totalFlagMass flags = (5/7:ℝ)*(∑ i, contacts i) := by
    simp only [flags,totalFlagMass,mul_sum]
  by_cases heavy : ∃ i, totalFlagMass flags+2*ell < 2*flags i
  · obtain ⟨i,iHeavy⟩ := heavy
    let a := contacts i
    let b := (∑ t, contacts t)-a
    have hM : (5/7:ℝ)*a > 2*(1-1/(9/5:ℝ))+(5/7:ℝ)*b := by
      rw [eq] at iHeavy
      change (5/7:ℝ)*(∑ t, contacts t)+2*ell < 2*((5/7)*a) at iHeavy
      dsimp [b]
      rw [ell_eq] at iHeavy
      change (5/7:ℝ)*(∑ t, contacts t)+2*(1-1/(9/5:ℝ)) < 2*((5/7)*a) at iHeavy
      linarith only [iHeavy]
    have hc : a ≤ h + log (4/3)/4 := contact_geometry i
    have p : gain ≤ a+b := by dsimp [b]; linarith only [payoff_cap]
    exact (heavy_flag hc hM p).le
  · have light : ∀ i, ¬ totalFlagMass flags+2*ell < 2*flags i := fun i h => heavy ⟨i,h⟩
    by_cases r : degree = 1
    · obtain act|⟨height,inactive⟩ := rational_stop r
      · have st := stable_rational_active act light
        rw [← r] at st
        exact stable_bound st
      · exact rational_mark_zero height inactive
    · exact stable_bound (stable_nonrational (by omega) (fun i => mul_nonneg (by norm_num) (cont_nonneg i)) light)

/-- Conversion of the common symmetric height to the exact spectral
slot of FiveWindowEstimates. All quantities refer to the same ensemble:
C is the two-plus-infinity sum of log absolute values of all three
coordinates. The factor 2/3 comes from the symmetric height itself. -/
theorem spectral_to_five_hit {gain H Ho Ntwo C A B G X O : ℝ}
    (spec : gain ≤ 2*H - 0.7)
    (height : H = Ho + Ntwo + A - C/3)
    (finite : G+B = gain - 2*Ho - 2*Ntwo)
    (coordinates : (2/3:ℝ)*C = X+O/20) :
    G + B + X + O/20 ≤ 2*A - 0.7 := by
  linarith only [spec,height,finite,coordinates]

/-- Two fourth-root halvings of the initial coordinate mean give
exactly the common-charge term in the adapter. -/
theorem coordinate_charge {X O init mid fin C : ℝ}
    (start : init = 2*X+O/10) (one : mid = init/2) (two : fin = mid/2)
    (three_coords : C = 3*fin) :
    (2/3:ℝ)*C = X+O/20 := by
  linarith only [start,one,two,three_coords]

end StrongRudin.SpectralSlice
#print axioms StrongRudin.SpectralSlice.single_mark_from_stable_or_heavy
#print axioms StrongRudin.SpectralSlice.spectral_to_five_hit
#print axioms StrongRudin.SpectralSlice.coordinate_charge
namespace StrongRudin.SpectralSlice
open Real StrongRudin.Archimedean

noncomputable def αMetric : ℝ := sqrt (1/(2*sqrt 3))
noncomputable def βMetric : ℝ := sqrt (sqrt 3 / 2)

/-- Actual real SL₂ matrix for the symmetric archimedean metric. -/
noncomputable def metricMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  !![αMetric, -βMetric; αMetric, βMetric]

theorem metric_det_one : metricMatrix.det = 1 := by
  unfold metricMatrix αMetric βMetric
  rw [Matrix.det_fin_two_of]
  have hs : 0 < sqrt (3:ℝ) := sqrt_pos.2 (by norm_num)
  have prod : sqrt (1/(2*sqrt 3:ℝ))*sqrt (sqrt 3/2) = 1/2 := by
    rw [← sqrt_mul (by positivity : (0:ℝ) ≤ 1/(2*sqrt 3))]
    have e : 1/(2*sqrt (3:ℝ))*(sqrt 3/2) = (1/2)^2 := by field_simp
    rw [e,sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)]
  linarith only [prod]

/-- Norm of the image of row (a,b) under the actual determinant-one
matrix equals the triplet norm used in the common A definition. -/
theorem metric_normSq_eq (a b : ℂ) :
   Complex.normSq ((αMetric:ℂ)*(a+b)) +
      Complex.normSq ((βMetric:ℂ)*(b-a)) = normSquared a b := by
  simp only [map_mul,Complex.normSq_ofReal,αMetric,βMetric,← pow_two]
  rw [sq_sqrt (by positivity : (0:ℝ) ≤ 1/(2*sqrt 3)),
    sq_sqrt (by positivity : (0:ℝ) ≤ sqrt 3/2)]
  have hs : 0 < sqrt (3:ℝ) := sqrt_pos.2 (by norm_num)
  unfold normSquared
  field_simp
  have h := sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  simp only [Complex.normSq_apply,Complex.add_re,Complex.add_im,Complex.sub_re,Complex.sub_im]
  nlinarith only [congrArg (fun t : ℝ => t*((b.re-a.re)^2+(b.im-a.im)^2)) h]

theorem target_height (v : Fin 3) :
    log (tripNorm
      (if v = 0 then (0:ℂ) else 1)
      (if v = 2 then (0:ℂ) else 1)) = S := by
  have corner₀ : normSquared 0 1 = 2/sqrt 3 := by
    unfold normSquared; norm_num [Complex.normSq_apply]
  have corner₁ : normSquared 1 1 = 2/sqrt 3 := by
    unfold normSquared; norm_num [Complex.normSq_apply]
  have corner₂ : normSquared 1 0 = 2/sqrt 3 := by
    unfold normSquared; norm_num [Complex.normSq_apply]
  have hc : v = 0 ∨ v = 1 ∨ v = 2 := by
    have t : ∀ w : Fin 3, w=0 ∨ w=1 ∨ w=2 := by decide
    exact t v
  have M :
    normSquared (if v = 0 then (0:ℂ) else 1) (if v = 2 then (0:ℂ) else 1) = 2/sqrt 3 := by
    rcases hc with h|h|h
    · rw [h,if_pos rfl,if_neg (by decide : (0:Fin 3) ≠ 2)]
      exact corner₀
    · rw [h,if_neg (by decide : (1:Fin 3) ≠ 0),if_neg (by decide : (1:Fin 3) ≠ 2)]
      exact corner₁
    · rw [h,if_neg (by decide : (2:Fin 3) ≠ 0),if_pos rfl]
      exact corner₂
  unfold tripNorm S
  rw [M,log_sqrt (by positivity),log_div (by norm_num) (by positivity),
    log_sqrt (by norm_num : (0:ℝ) ≤ 3), log_div (by norm_num) (by norm_num),
    show (4:ℝ)=2^2 by norm_num,log_pow]
  ring

end StrongRudin.SpectralSlice
#print axioms StrongRudin.SpectralSlice.metric_det_one
#print axioms StrongRudin.SpectralSlice.metric_normSq_eq
#print axioms StrongRudin.SpectralSlice.target_height
namespace StrongRudin.SpectralSlice

/-- The three flagged charts use authentic GL₂(ℤ) rows, with determinant
−1, +1, +1 respectively. -/
def flagMatrix (v : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ :=
  if v = 0 then !![0,1;1,0] else
  if v = 1 then !![1,1;-1,0] else !![1,0;0,1]

theorem flag_det (v : Fin 3) : (flagMatrix v).det = 1 ∨ (flagMatrix v).det = -1 := by
  have cases : ∀ g : Fin 3, g=0 ∨ g=1 ∨ g=2 := by decide
  rcases cases v with rfl|rfl|rfl
  · rw [flagMatrix,if_pos rfl, Matrix.det_fin_two_of]; norm_num
  · rw [flagMatrix,if_neg (by decide : (1:Fin 3) ≠ 0),if_pos rfl,Matrix.det_fin_two_of]
    norm_num
  · rw [flagMatrix,if_neg (by decide : (2:Fin 3) ≠ 0),if_neg (by decide : (2:Fin 3) ≠ 1),
      Matrix.det_fin_two_of]
    norm_num

variable {F : Type*} [Field F]

def flagCoord (v : Fin 3) (z : F) : F :=
  if v = 0 then z else if v=1 then 1-z else z⁻¹

def flagScale (v : Fin 3) (z : F) : F := if v = 2 then z else 1

theorem flag_projective_coordinates (v : Fin 3) {z : F} (zz : z ≠ 0) :
    (z,1) = ((flagScale v z)*((flagMatrix v 0 0:F) + flagCoord v z*(flagMatrix v 1 0:F)),
              (flagScale v z)*((flagMatrix v 0 1:F) + flagCoord v z*(flagMatrix v 1 1:F))) := by
  have cases : ∀ g : Fin 3, g=0 ∨ g=1 ∨ g=2 := by decide
  rcases cases v with rfl|rfl|rfl
  · simp [flagMatrix,flagScale,flagCoord,show (0:Fin 3) ≠ 2 by decide]
  · simp [flagMatrix,flagScale,flagCoord,show (1:Fin 3) ≠ 0 by decide,show (1:Fin 3) ≠ 2 by decide]
  · simp [flagMatrix,flagScale,flagCoord,show (2:Fin 3) ≠ 0 by decide,show (2:Fin 3) ≠ 1 by decide,zz]

end StrongRudin.SpectralSlice
#print axioms StrongRudin.SpectralSlice.flag_det
#print axioms StrongRudin.SpectralSlice.flag_projective_coordinates
namespace StrongRudin.SpectralSlice
open Real StrongRudin.Archimedean

private theorem coordinate_scale : exp S = sqrt (2/sqrt (3:ℝ)) := by
  have h : 0 < (2:ℝ)/sqrt 3 := by positivity
  have e : log (sqrt (2/sqrt (3:ℝ))) = S := by
    unfold S
    rw [log_sqrt h.le, log_div (by norm_num) (by positivity),
      log_sqrt (by norm_num : (0:ℝ) ≤ 3), log_div (by norm_num) (by norm_num),
      show (4:ℝ) = 2^2 by norm_num,log_pow]
    ring
  rw [← e,exp_log (sqrt_pos.2 h)]

/-- The sharp coordinate functional bound in the actual determinant-one
metric. The other two coordinates are obtained by symmetry. -/
theorem coordinate_contact_norm (a b : ℂ) :
    ‖a‖ ≤ exp S * tripNorm a b := by
  rw [coordinate_scale]
  unfold tripNorm normSquared
  rw [← sqrt_mul (by positivity : (0:ℝ) ≤ 2/sqrt 3),Complex.norm_def]
  apply sqrt_le_sqrt
  have h3 : 0 < sqrt (3:ℝ) := sqrt_pos.2 (by norm_num)
  rw [show 2 / sqrt (3:ℝ) * ((Complex.normSq a + Complex.normSq b +
    Complex.normSq (b-a))/sqrt 3) =
      2*(Complex.normSq a+Complex.normSq b+Complex.normSq (b-a))/(sqrt 3)^2 by ring,
    sq_sqrt (by norm_num : (0:ℝ)≤3)]
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<3)).2
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im]
  nlinarith [sq_nonneg (2*b.re-a.re),sq_nonneg (2*b.im-a.im)]

theorem three_coordinate_contact_norm (a b : ℂ) :
    ‖a‖ ≤ exp S * tripNorm a b ∧ ‖b‖ ≤ exp S * tripNorm a b ∧
      ‖b-a‖ ≤ exp S * tripNorm a b := by
  refine ⟨coordinate_contact_norm a b,?_,?_⟩
  · have e : tripNorm b a = tripNorm a b := by
      unfold tripNorm normSquared
      rw [← neg_sub,Complex.normSq_neg,add_comm (Complex.normSq b)]
    exact (coordinate_contact_norm b a).trans_eq (congrArg (fun x => exp S*x) e)
  · have e : tripNorm (b-a) b = tripNorm a b := by
      unfold tripNorm normSquared
      rw [show b-(b-a) = a by ring]
      ring_nf
    exact (coordinate_contact_norm (b-a) b).trans_eq (congrArg (fun x => exp S*x) e)

end StrongRudin.SpectralSlice
#print axioms StrongRudin.SpectralSlice.three_coordinate_contact_norm
namespace StrongRudin.SpectralSlice
open Finset Real StrongRudin.Archimedean

/-- Geometric input to FlagBalance.heavy_flag, with exactly one use of
the product formula for the specified nonzero vanishing coordinate.
All logs are evaluated on the same chosen representative. -/
theorem contact_from_product_formula {P I : Type*} [Fintype P] [Fintype I]
    (fwt : P → ℝ) (iwt : I → ℝ)
    (logCoordinateFin logNormFin contact : P → ℝ)
    (logCoordinateInf logNormInf : I → ℝ) {h : ℝ}
    (wf : ∀ p, 0 ≤ fwt p) (wi : ∀ v, 0 ≤ iwt v)
    (sumWi : ∑ v, iwt v = 1)
    (finite : ∀ p, logCoordinateFin p + contact p ≤ logNormFin p)
    (inf : ∀ v, logCoordinateInf v ≤ logNormInf v+S)
    (product_formula : (∑ p, fwt p * logCoordinateFin p)+(∑ v, iwt v*logCoordinateInf v) = 0)
    (height : h = (∑ p, fwt p*logNormFin p)+(∑ v, iwt v*logNormInf v)) :
    (∑ p, fwt p*contact p) ≤ h+S := by
  have h₁ := sum_le_sum (s := (univ : Finset P)) (fun p _ =>
    mul_le_mul_of_nonneg_left (finite p) (wf p))
  have h₂ := sum_le_sum (s := (univ : Finset I)) (fun v _ =>
    mul_le_mul_of_nonneg_left (inf v) (wi v))
  simp only [mul_add,sum_add_distrib,← sum_mul,sumWi,one_mul] at h₁ h₂
  linarith only [h₁,h₂,product_formula,height]

/-- At infinity each nonzero coordinate individually satisfies the
logarithmic comparison used by contact_from_product_formula. -/
theorem geometric_log_contacts {a b : ℂ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : b-a ≠ 0) :
    log ‖a‖ ≤ log (tripNorm a b)+S ∧ log ‖b‖ ≤ log (tripNorm a b)+S ∧
      log ‖b-a‖ ≤ log (tripNorm a b)+S := by
  have p := tripNorm_pos (Or.inl ha : a ≠ 0 ∨ b ≠ 0)
  have hand (z : ℂ) (hz : z ≠ 0) (bound : ‖z‖ ≤ exp S * tripNorm a b) :
      log ‖z‖ ≤ log (tripNorm a b)+S := by
    have l := log_le_log (norm_pos_iff.mpr hz) bound
    rw [log_mul (exp_pos _).ne' p.ne',log_exp,add_comm] at l
    exact l
  obtain ⟨ca,cb,cc⟩ := three_coordinate_contact_norm a b
  exact ⟨hand a ha ca,hand b hb cb,hand (b-a) hc cc⟩

end StrongRudin.SpectralSlice
#print axioms StrongRudin.SpectralSlice.contact_from_product_formula
#print axioms StrongRudin.SpectralSlice.geometric_log_contacts
