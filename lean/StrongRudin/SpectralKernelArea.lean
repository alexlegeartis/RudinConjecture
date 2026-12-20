import StrongRudin.SpectralSlice
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace StrongRudin.SpectralSlice
open Real Set Finset

noncomputable def clipBand (v : ℝ) : ℝ := max 1 (min T v)
noncomputable def cutLow (d w : ℝ) : ℝ := clipBand (d/w)
noncomputable def cutHigh (c d w : ℝ) : ℝ := clipBand ((2*c-d)/w)

theorem one_le_clipBand (v : ℝ) : 1 ≤ clipBand v := le_max_left _ _
theorem clipBand_le_T (v : ℝ) : clipBand v ≤ T :=
  max_le (by norm_num [T]) (min_le_left _ _)

theorem cuts_order {c d w : ℝ} (h : d ≤ c) (hw : 0 < w) :
    cutLow d w ≤ cutHigh c d w := by
  apply max_le_max_left
  exact min_le_min_left _ (div_le_div_of_nonneg_right (by linarith) hw.le)

theorem below_clip {v u : ℝ} (h1 : 1 < u) (h : u < clipBand v) : u < v := by
  rcases lt_max_iff.mp h with e | e
  · exact (h1.not_ge e.le).elim
  · exact e.trans_le (min_le_right _ _)

theorem above_clip {v u : ℝ} (hT : u < T) (h : clipBand v < u) : v < u := by
  rcases min_lt_iff.mp ((le_max_right (1:ℝ) (min T v)).trans_lt h) with bad | good
  · exact (hT.not_ge bad.le).elim
  · exact good

noncomputable def kernelDensity (c d w u : ℝ) : ℝ := I₂ c d (u*w)/u^2

noncomputable def lowPrimitive (w u : ℝ) : ℝ := w*log u
noncomputable def middlePrimitive (d u : ℝ) : ℝ := -(d*u⁻¹)
noncomputable def highPrimitive (c w u : ℝ) : ℝ := -(2*c*u⁻¹) - w*log u

/-- The common area for Lemma 2.4 / Thm 2.1, determined by c,d,w.
For positive weight the breakpoints are clipped to the band; with zero
weight no breakpoint occurs and the minimum can be negative. -/
noncomputable def kernelArea (c d w : ℝ) : ℝ :=
  if 0 < w then
    let l := cutLow d w
    let h := cutHigh c d w
    (lowPrimitive w l-lowPrimitive w 1) +
    (middlePrimitive d h-middlePrimitive d l) +
    (highPrimitive c w T-highPrimitive c w h)
  else ell*min 0 d

theorem deriv_low {w u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (lowPrimitive w) (u*w/u^2) u := by
  unfold lowPrimitive
  have h := (hasDerivAt_log hu).const_mul w
  rw [show u*w/u^2 = w*u⁻¹ by field_simp]
  exact h

theorem deriv_middle {d u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (middlePrimitive d) (d/u^2) u := by
  unfold middlePrimitive
  have h := ((hasDerivAt_inv hu).const_mul d).neg
  rw [show d/u^2 = -(d*-(u^2)⁻¹) by ring]
  exact h

theorem deriv_high {c w u : ℝ} (hu : u ≠ 0) :
    HasDerivAt (highPrimitive c w) ((2*c-u*w)/u^2) u := by
  unfold highPrimitive
  have h := (((hasDerivAt_inv hu).const_mul (2*c)).neg).sub ((hasDerivAt_log hu).const_mul w)
  rw [show (2*c-u*w)/u^2 = -(2*c*-(u^2)⁻¹)-w*u⁻¹ by field_simp]
  exact h

theorem density_low {c d w u : ℝ} (hd : d ≤ c) (hw : 0 < w)
    (hu : u ∈ Ioo 1 (cutLow d w)) :
    HasDerivAt (lowPrimitive w) (kernelDensity c d w u) u := by
  have w' := (lt_div_iff₀ hw).mp (below_clip hu.1 hu.2)
  rw [kernelDensity,kernel_split hd,if_pos w'.le]
  exact deriv_low (by linarith [hu.1])

theorem density_middle {c d w u : ℝ} (hd : d ≤ c) (hw : 0 < w)
    (hu : u ∈ Ioo (cutLow d w) (cutHigh c d w)) :
    HasDerivAt (middlePrimitive d) (kernelDensity c d w u) u := by
  have h1 : 1 < u := (one_le_clipBand _).trans_lt hu.1
  have hT : u < T := hu.2.trans_le (clipBand_le_T _)
  have wlo := (div_lt_iff₀ hw).mp (above_clip hT hu.1)
  have whi := (lt_div_iff₀ hw).mp (below_clip h1 hu.2)
  rw [kernelDensity,kernel_split hd,if_neg wlo.not_ge,if_pos whi.le]
  exact deriv_middle (by linarith)

theorem density_high {c d w u : ℝ} (hd : d ≤ c) (hw : 0 < w)
    (hu : u ∈ Ioo (cutHigh c d w) T) :
    HasDerivAt (highPrimitive c w) (kernelDensity c d w u) u := by
  have h1 : 1 < u := (one_le_clipBand _).trans_lt hu.1
  have whi := (div_lt_iff₀ hw).mp (above_clip hu.2 hu.1)
  have lo : d < u*w := by linarith
  rw [kernelDensity,kernel_split hd,if_neg lo.not_ge,if_neg whi.not_ge]
  exact deriv_high (by linarith)

theorem density_inactive {c d u : ℝ} (hc : 0 ≤ c) (hu : 0 < u) :
    HasDerivAt (middlePrimitive (min 0 d)) (kernelDensity c d 0 u) u := by
  simp only [kernelDensity,inactive_kernel hc]
  exact deriv_middle hu.ne'

end StrongRudin.SpectralSlice
#print axioms StrongRudin.SpectralSlice.density_low
#print axioms StrongRudin.SpectralSlice.density_middle
#print axioms StrongRudin.SpectralSlice.density_high
#print axioms StrongRudin.SpectralSlice.density_inactive
namespace StrongRudin.SpectralSlice
open Real Set Finset

/-- Bound an actual primitive difference on any branch with the
comparison primitive of c/u². Uses no interval-integral import. -/
theorem primitive_branch_le {F : ℝ → ℝ} {f : ℝ → ℝ} {l r c : ℝ}
    (lpos : 0 < l) (lr : l ≤ r) (cont : ContinuousOn F (Icc l r))
    (der : ∀ u ∈ Ioo l r, HasDerivAt F (f u) u)
    (major : ∀ u ∈ Ioo l r, f u ≤ c/u^2) :
    F r-F l ≤ c*(l⁻¹-r⁻¹) := by
  by_cases h : l=r
  · simp [h]
  · have lt : l < r := lt_of_le_of_ne lr h
    let G (u : ℝ) := F u+c*u⁻¹
    have pos {u : ℝ} (hu : u ∈ Icc l r) : 0 < u := lpos.trans_le hu.1
    have gcont : ContinuousOn G (Icc l r) := by
      apply cont.add
      intro u hu
      exact ((hasDerivAt_inv (pos hu).ne').const_mul c).continuousAt.continuousWithinAt
    let gp (u : ℝ) := f u-c/u^2
    have gder (u : ℝ) (hu : u ∈ Ioo l r) : HasDerivAt G (gp u) u := by
      have t := (der u hu).add ((hasDerivAt_inv (lpos.trans hu.1).ne').const_mul c)
      change HasDerivAt G (f u + c * -(u^2)⁻¹) u at t
      rw [show f u + c * -(u^2)⁻¹ = gp u by dsimp [gp]; ring] at t
      exact t
    obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope G gp lt gcont gder
    have gpn : gp u ≤ 0 := sub_nonpos.mpr (major u hu)
    have q := (div_le_iff₀ (sub_pos.mpr lt)).1 (e ▸ gpn)
    dsimp [G] at q
    linarith only [q]

/-- Checked evaluation of one local kernel comes with its universal bound
used in the overweight flag branch. -/
theorem kernelArea_le {c d w : ℝ} (hc : 0 ≤ c) (hd : d ≤ c) :
    kernelArea c d w ≤ c*ell := by
  have Le (l r : ℝ) (u : ℝ) (_ : u ∈ Ioo l r) : kernelDensity c d w u ≤ c/u^2 :=
    div_le_div_of_nonneg_right (kernel_min_le_scaled_contact c d (u*w)) (sq_nonneg _)
  by_cases hw : 0 < w
  · rw [kernelArea,if_pos hw]
    let l := cutLow d w
    let r := cutHigh c d w
    have ol : 1 ≤ l := one_le_clipBand _
    have lr : l ≤ r := cuts_order hd hw
    have rh : r ≤ T := clipBand_le_T _
    have lpos : 0 < l := by linarith
    have rpos : 0 < r := lpos.trans_le lr
    have lo := primitive_branch_le (l:=1) (r:=l) (c:=c) (f:=kernelDensity c d w)
      (by norm_num) ol
      (fun u hu => (deriv_low (w:=w) (u:=u) (by linarith [hu.1])).continuousAt.continuousWithinAt)
      (fun u hu => density_low hd hw hu) (Le 1 l)
    have mid := primitive_branch_le (l:=l) (r:=r) (c:=c) (f:=kernelDensity c d w)
      lpos lr
      (fun u hu => (deriv_middle (d:=d) (u:=u) (by linarith [hu.1])).continuousAt.continuousWithinAt)
      (fun u hu => density_middle hd hw hu) (Le l r)
    have hi := primitive_branch_le (l:=r) (r:=T) (c:=c) (f:=kernelDensity c d w)
      rpos rh
      (fun u hu => (deriv_high (c:=c) (w:=w) (u:=u) (by linarith [hu.1])).continuousAt.continuousWithinAt)
      (fun u hu => density_high hd hw hu) (Le r T)
    change lowPrimitive w l-lowPrimitive w 1 + (middlePrimitive d r-middlePrimitive d l) +
      (highPrimitive c w T-highPrimitive c w r) ≤ c*ell
    rw [ell_eq,one_div]
    norm_num at lo
    linarith only [lo,mid,hi]
  · rw [kernelArea,if_neg hw]
    have hl : 0 ≤ ell := by norm_num [ell]
    rw [mul_comm ell]
    exact mul_le_mul_of_nonneg_right ((min_le_left 0 d).trans hc) hl

noncomputable def payoff (p : ℕ) (c d : ℝ) : ℝ :=
  (kernelArea c d (activeWeight p c)-S*activeWeight p c)/ell

noncomputable def activeContact (p : ℕ) (c : ℝ) : ℝ :=
  if p ≠ 2 ∧ log p < c then c else 0

theorem payoff_cap {p : ℕ} {c d : ℝ} (hc : 0 ≤ c) (hd : d ≤ c) :
    payoff p c d ≤ activeContact p c := by
  have ellpos : 0 < ell := by norm_num [ell]
  unfold payoff activeContact activeWeight
  split_ifs with act
  · apply (div_le_iff₀ ellpos).2
    have hs : 0 ≤ S := by unfold S; positivity [log_nonneg (by norm_num : (1:ℝ) ≤ 4/3)]
    have cost : 0 ≤ S*(5/7*c) := by positivity
    exact (sub_le_self _ cost).trans (kernelArea_le hc hd)
  · rw [kernelArea,if_neg (by norm_num : ¬ (0:ℝ) < 0)]
    apply (div_le_iff₀ ellpos).2
    simp only [mul_zero,sub_zero,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos ellpos.le (min_le_left _ _)

end StrongRudin.SpectralSlice
#print axioms StrongRudin.SpectralSlice.primitive_branch_le
#print axioms StrongRudin.SpectralSlice.kernelArea_le
#print axioms StrongRudin.SpectralSlice.payoff_cap
namespace StrongRudin.SpectralSlice
open Real Set Finset

/-- Only additivity and Newton–Leibniz on an ordinary interval are needed
to identify the concrete width with the integral in Lemma 2.4. The
integrand is given once and evaluated on the three adjacent intervals. -/
structure IntegralRules (f : ℝ → ℝ) (value : ℝ → ℝ → ℝ) : Prop where
  add : ∀ a b c, 0 < a → a ≤ b → b ≤ c → value a b + value b c = value a c
  primitive : ∀ a b g, 0 < a → a ≤ b → ContinuousOn g (Set.Icc a b) →
      (∀ u ∈ Set.Ioo a b, HasDerivAt g (f u) u) → value a b = g b-g a

theorem kernelDensity_continuousOn_positive (c d w : ℝ) :
    ContinuousOn (kernelDensity c d w) (Set.Ioi (0:ℝ)) := by
  intro u hu
  have hwu : Continuous (fun t : ℝ => t*w) := continuous_id.mul continuous_const
  have num : Continuous (fun t : ℝ => I₂ c d (t*w)) :=
    hwu.min (continuous_const.min (continuous_const.sub hwu))
  have den : Continuous (fun t : ℝ => t^2) := continuous_id.pow 2
  exact (num.continuousAt.div den.continuousAt
    (pow_ne_zero _ (show 0 < u from hu).ne')).continuousWithinAt

/-- The interval evaluator in the external theorem cannot be assigned a
free number. Its actual kernel area is the explicit expression with the
two clipped breakpoints (including zero-width branches). -/
theorem interval_value_eq_kernelArea
    {c d w : ℝ} (hc : 0 ≤ c) (hd : d ≤ c) (hw : 0 ≤ w)
    {val : ℝ → ℝ → ℝ} (law : IntegralRules (kernelDensity c d w) val) :
    val 1 T = kernelArea c d w := by
  have t1 : 1 ≤ T := by norm_num [T]
  by_cases wp : 0 < w
  · rw [kernelArea,if_pos wp]
    let l := cutLow d w
    let r := cutHigh c d w
    have lo : 1 ≤ l := one_le_clipBand _
    have lr : l ≤ r := cuts_order hd wp
    have hi : r ≤ T := clipBand_le_T _
    have lp : 0 < l := by linarith
    have rp : 0 < r := lp.trans_le lr
    have e1 := law.primitive 1 l (lowPrimitive w) (by norm_num) lo
      (fun u hu => (deriv_low (w:=w) (u:=u) (by linarith [hu.1])).continuousAt.continuousWithinAt)
      (fun u hu => density_low hd wp hu)
    have e2 := law.primitive l r (middlePrimitive d) lp lr
      (fun u hu => (deriv_middle (d:=d) (u:=u) (by linarith [hu.1])).continuousAt.continuousWithinAt)
      (fun u hu => density_middle hd wp hu)
    have e3 := law.primitive r T (highPrimitive c w) rp hi
      (fun u hu => (deriv_high (c:=c) (w:=w) (u:=u) (by linarith [hu.1])).continuousAt.continuousWithinAt)
      (fun u hu => density_high hd wp hu)
    rw [← law.add 1 r T (by norm_num) (lo.trans lr) hi, ← law.add 1 l r (by norm_num) lo lr, e1,e2,e3]
  · have z : w=0 := le_antisymm (le_of_not_gt wp) hw
    subst w
    rw [kernelArea,if_neg (by norm_num : ¬ (0:ℝ)<0)]
    rw [law.primitive 1 T (middlePrimitive (min 0 d)) (by norm_num) t1
      (fun u hu => (deriv_middle (d:= min 0 d) (u:=u) (by linarith [hu.1])).continuousAt.continuousWithinAt)
      (fun u hu => density_inactive hc (by linarith [hu.1]))]
    unfold middlePrimitive
    rw [ell_eq,one_div]
    norm_num
    ring

/-- The stable specialization with genuinely evaluated two-layer widths.
Only the two named external spectral inequalities and the margin are
still assumed, besides the arithmetic data for the mark. -/
theorem stable_with_kernel {P : Type*} [Fintype P]
    (mass : P → ℝ) (prime : P → ℕ) (c d G : P → ℝ)
    {h Gamma : ℝ}
    (m_nonneg : ∀ v, 0 ≤ mass v) (hc : ∀ v, 0 ≤ c v) (hd : ∀ v, d v ≤ c v)
    (interval : P → ℝ → ℝ → ℝ)
    (interval_law : ∀ v,
      IntegralRules (kernelDensity (c v) (d v) (activeWeight (prime v) (c v))) (interval v))
    (isolated_layer_2_4 : ∀ v, interval v 1 T ≤ G v)
    (stable_theorem_2_1 :
      (∑ v, mass v * (G v - S*activeWeight (prime v) (c v))) ≤
        ell*(2*h + correction Gamma))
    (constant : correction Gamma ≤ -0.7) :
    (∑ v, mass v * payoff (prime v) (c v) (d v)) ≤ 2*h - 0.7 := by
  apply global_stable_slice mass (fun v => activeWeight (prime v) (c v))
    (fun v => kernelArea (c v) (d v) (activeWeight (prime v) (c v))) G m_nonneg _ stable_theorem_2_1 constant
  intro v
  have wpos : 0 ≤ activeWeight (prime v) (c v) := by
    unfold activeWeight
    split <;> positivity [hc v]
  exact (interval_value_eq_kernelArea (hc v) (hd v) wpos (interval_law v)).symm.le.trans
    (isolated_layer_2_4 v)

end StrongRudin.SpectralSlice
#print axioms StrongRudin.SpectralSlice.interval_value_eq_kernelArea
#print axioms StrongRudin.SpectralSlice.stable_with_kernel
namespace StrongRudin.SpectralSlice
open Real Finset

/-- Total contact at one of the three flags, retaining the given local
degrees on every prime fiber instead of identifying equal attachments. -/
noncomputable def groupedContact {P : Type*} [Fintype P]
    (mass : P → ℝ) (prime : P → ℕ) (c : P → ℝ) (flag : P → Fin 3) (i : Fin 3) : ℝ :=
  ∑ v : P with flag v=i, mass v*activeContact (prime v) (c v)

theorem sum_groupedContact {P : Type*} [Fintype P]
    (mass : P → ℝ) (prime : P → ℕ) (c : P → ℝ) (flag : P → Fin 3) :
    (∑ i, groupedContact mass prime c flag i) =
      ∑ v, mass v*activeContact (prime v) (c v) := by
  unfold groupedContact
  exact sum_fiberwise_of_maps_to (s:= (univ : Finset P)) (t:= (univ : Finset (Fin 3)))
      (g := flag) (fun _ _ => mem_univ _) _

theorem grouped_nonnegative {P : Type*} [Fintype P]
    (mass : P → ℝ) (prime : P → ℕ) (c : P → ℝ) (flag : P → Fin 3)
    (hm : ∀ v, 0 ≤ mass v) (hc : ∀ v, 0 ≤ c v) :
    ∀ i, 0 ≤ groupedContact mass prime c flag i := by
  intro i
  apply sum_nonneg
  intro v _
  apply mul_nonneg (hm v)
  unfold activeContact
  split <;> positivity [hc v]

theorem total_payoff_le_contact {P : Type*} [Fintype P]
    (mass : P → ℝ) (prime : P → ℕ) (c d : P → ℝ) (flag : P → Fin 3)
    (hm : ∀ v, 0 ≤ mass v) (hc : ∀ v, 0 ≤ c v) (hd : ∀ v, d v ≤ c v) :
    (∑ v, mass v*payoff (prime v) (c v) (d v)) ≤ ∑ i, groupedContact mass prime c flag i := by
  rw [sum_groupedContact]
  exact sum_le_sum (fun v _ => mul_le_mul_of_nonneg_left (payoff_cap (hc v) (hd v)) (hm v))

/-- Across a rational active prime the full fiber carries mass one.
This is the exact weighting used to dominate the rational mark's mass;
one active embedding alone would not suffice. -/
theorem rational_prime_fiber_weight {P : Type*} [Fintype P]
    (mass : P → ℝ) (prime : P → ℕ) (c : P → ℝ) (flag : P → Fin 3)
    (hm : ∀ v, 0 ≤ mass v) (hc : ∀ v, 0 ≤ c v)
    {p₀ : ℕ} (p3 : 3 ≤ p₀) (fiber : ∑ v : P with prime v = p₀, mass v = 1)
    (c2 : ∀ v, prime v = p₀ → 2*log (p₀:ℝ) ≤ c v) :
    (5/7:ℝ)*(2*log 3) ≤ totalFlagMass (fun i => (5/7)*groupedContact mass prime c flag i) := by
  have p0 : (3:ℝ) ≤ p₀ := by exact_mod_cast p3
  have l3 : log 3 ≤ log (p₀:ℝ) := log_le_log (by norm_num) p0
  have lp : 0 < log (p₀:ℝ) := by linarith [log_three_gt_d9]
  have bound (v : P) (hv : v ∈ (univ : Finset P).filter (fun v => prime v=p₀)) :
      mass v * (2*log 3) ≤ mass v*activeContact (prime v) (c v) := by
    have pv := (mem_filter.mp hv).2
    have vv := c2 v pv
    apply mul_le_mul_of_nonneg_left _ (hm v)
    unfold activeContact
    rw [pv, if_pos ⟨by omega,by linarith⟩]
    linarith
  have H := sum_le_sum (s := (univ : Finset P).filter (fun v => prime v=p₀)) bound
  rw [← sum_mul, fiber,one_mul] at H
  have H₂ := sum_le_sum_of_subset_of_nonneg (filter_subset (fun v : P => prime v=p₀) univ)
    (f := fun v => mass v*activeContact (prime v) (c v))
    (fun v _ _ => mul_nonneg (hm v) (by unfold activeContact; split <;> positivity [hc v]))
  unfold totalFlagMass
  rw [← mul_sum,sum_groupedContact]
  exact mul_le_mul_of_nonneg_left (H.trans H₂) (by norm_num)

end StrongRudin.SpectralSlice
#print axioms StrongRudin.SpectralSlice.total_payoff_le_contact
#print axioms StrongRudin.SpectralSlice.rational_prime_fiber_weight
namespace StrongRudin.SpectralSlice
open Finset Real

theorem payoff_inactive {p : ℕ} {c d : ℝ}
    (hc : 0 ≤ c) (hd : d ≤ c) (inactive : ¬ (p ≠ 2 ∧ log p < c)) :
    payoff p c d ≤ 0 := by
  simpa only [activeContact,if_neg inactive] using payoff_cap (p:=p) hc hd

/-- Evaluation of the three-flag mark, with all contact and width sums
computed from the same finite collection of local data. Arithmetic
input at rational marks is stated on the complete prime fiber. -/
theorem single_mark_evaluated_slice {P : Type*} [Fintype P]
    (mass : P → ℝ) (prime : P → ℕ) (c d G : P → ℝ) (flag : P → Fin 3)
    {degree : ℕ} (degree_pos : 0 < degree) {h Gamma : ℝ}
    (m_nonneg : ∀ v, 0 ≤ mass v) (hc : ∀ v, 0 ≤ c v) (hd : ∀ v, d v ≤ c v)
    (isolated_layer_2_4 : ∀ v, kernelArea (c v) (d v) (activeWeight (prime v) (c v)) ≤ G v)
    (stable_theorem_2_1 :
      StableOneMark (fun j => (5/7)*groupedContact mass prime c flag j) degree →
      (∑ v, mass v*(G v-S*activeWeight (prime v) (c v))) ≤ ell*(2*h+correction Gamma))
    (contact_geometry : ∀ i, groupedContact mass prime c flag i ≤ h+S)
    (rational_stop : degree=1 →
      (∃ p₀ ≥ 3, (∑ v : P with prime v=p₀, mass v) = 1 ∧
        ∀ v, prime v=p₀ → 2*log (p₀:ℝ) ≤ c v) ∨
      ((log 12)/2 ≤ 2*h ∧ ∀ v, ¬ (prime v ≠ 2 ∧ log (prime v) < c v)))
    (constant : correction Gamma ≤ -0.7) :
    (∑ v, mass v*payoff (prime v) (c v) (d v)) ≤ 2*h-0.7 := by
  apply single_mark_from_stable_or_heavy (groupedContact mass prime c flag) degree_pos
    (grouped_nonnegative mass prime c flag m_nonneg hc) contact_geometry
    (total_payoff_le_contact mass prime c d flag m_nonneg hc hd)
  · intro hdg
    rcases rational_stop hdg with ⟨p₀,hp,hF,hC⟩ | ⟨hq,stop⟩
    · exact Or.inl (rational_prime_fiber_weight mass prime c flag m_nonneg hc hp hF hC)
    · refine Or.inr ⟨hq, sum_nonpos ?_⟩
      intro v _
      exact mul_nonpos_of_nonneg_of_nonpos (m_nonneg v) (payoff_inactive (hc v) (hd v) (stop v))
  · intro st
    exact global_stable_slice mass (fun v => activeWeight (prime v) (c v))
      (fun v => kernelArea (c v) (d v) (activeWeight (prime v) (c v))) G m_nonneg
      isolated_layer_2_4 (stable_theorem_2_1 st) constant

end StrongRudin.SpectralSlice
#print axioms StrongRudin.SpectralSlice.single_mark_evaluated_slice
