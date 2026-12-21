import StrongRudin.FixedPivotOddGaugedWidth
import StrongRudin.FixedPivotNumberFieldHeight
import StrongRudin.CanonicalRadicalNumberField
import StrongRudin.FixedPivotOddHandoff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus


namespace StrongRudin.SpectralSlice
open MeasureTheory

theorem volumeKernelRules (c d w : ℝ) :
    IntegralRules (kernelDensity c d w) (fun l r => ∫ u in l..r, kernelDensity c d w u) := by
  have integ (l r : ℝ) (lp : 0 < l) (lr : l ≤ r) :
      IntervalIntegrable (kernelDensity c d w) volume l r :=
    ContinuousOn.intervalIntegrable_of_Icc lr
      ((kernelDensity_continuousOn_positive c d w).mono (fun _ hu => lp.trans_le hu.1))
  refine ⟨?_,?_⟩
  · intro a b c ha ab bc
    exact intervalIntegral.integral_add_adjacent_intervals
      (integ a b ha ab) (integ b c (ha.trans_le ab) bc)
  · intro a b g ha ab con der
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ab con der (integ a b ha ab)

theorem volumeKernel_exact {c d w : ℝ} (hc : 0 ≤ c) (hd : d ≤ c) (hw : 0 ≤ w) :
    (∫ u in (1:ℝ)..T, kernelDensity c d w u) = kernelArea c d w :=
  interval_value_eq_kernelArea hc hd hw (volumeKernelRules c d w)
end StrongRudin.SpectralSlice

namespace StrongRudin.SpectralSlice
open Real Set Finset MeasureTheory
private theorem ker_down {c d d' w D : ℝ} (hc : 0 ≤ c) (hd : d ≤ c) (hd' : d' ≤ c)
    (hw : 0 ≤ w) (hD : 0 ≤ D) (cmp : d' - D ≤ d) :
    kernelArea c d' w - D*ell ≤ kernelArea c d w := by
  let f := kernelDensity c d' w
  let g := kernelDensity c d w
  let h := fun u : ℝ => D/u^2
  have ht : (1:ℝ) ≤ T := by norm_num [T]
  have intF : IntervalIntegrable f volume 1 T :=
    ContinuousOn.intervalIntegrable_of_Icc ht
      ((kernelDensity_continuousOn_positive c d' w).mono
        (fun _ hx => zero_lt_one.trans_le hx.1))
  have intG : IntervalIntegrable g volume 1 T :=
    ContinuousOn.intervalIntegrable_of_Icc ht
      ((kernelDensity_continuousOn_positive c d w).mono
        (fun _ hx => zero_lt_one.trans_le hx.1))
  have hpos : ∀ u ∈ Icc (1:ℝ) T, 0 < u := fun _ hx => zero_lt_one.trans_le hx.1
  have hp := fun u hu => ((hasDerivAt_inv (hpos u hu).ne').const_mul (-D))
  have intH : IntervalIntegrable h volume 1 T :=
    ContinuousOn.intervalIntegrable_of_Icc ht (fun u hu => by
      exact continuousAt_const.div
        ((continuousAt_id.pow 2)) (pow_ne_zero 2 (hpos u hu).ne') |>.continuousWithinAt)
  have ih : (∫ u in (1:ℝ)..T, h u) = D*ell := by
    have H (u : ℝ) (hu : u ∈ Ioo (1:ℝ) T) : HasDerivAt (fun x : ℝ => -D*x⁻¹) (h u) u := by
      simpa only [h, div_eq_mul_inv, neg_mul_neg] using hp u (Ioo_subset_Icc_self hu)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht
      (fun u hu => (hp u hu).continuousAt.continuousWithinAt) H intH, ell_eq]
    ring
  have hx (u : ℝ) (_ : u ∈ Icc (1:ℝ) T) : f u ≤ g u+h u := by
    have m : I₂ c d' (u*w)-D ≤ I₂ c d (u*w) := by
      unfold I₂
      refine le_min ?_ (le_min ?_ ?_)
      · linarith only [hD,min_le_left (u*w) (min d' (2*c-u*w))]
      · linarith only [cmp,(min_le_right (u*w) (min d' (2*c-u*w))).trans (min_le_left _ _)]
      · linarith only [hD,(min_le_right (u*w) (min d' (2*c-u*w))).trans (min_le_right _ _)]
    change I₂ c d' (u*w)/u^2 ≤ I₂ c d (u*w)/u^2 + D/u^2
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith only [m]) (sq_nonneg u)
  have mono := intervalIntegral.integral_mono_on ht intF (intG.add intH) hx
  rw [intervalIntegral.integral_add intG intH, ih] at mono
  change (∫ u in (1:ℝ)..T, kernelDensity c d' w u) ≤
    (∫ u in (1:ℝ)..T, kernelDensity c d w u) + D*ell at mono
  rw [volumeKernel_exact hc hd' hw,volumeKernel_exact hc hd hw] at mono
  linarith only [mono]

private theorem payoff_down {p : ℕ} {c d d' D : ℝ} (hc : 0 ≤ c)
    (hd : d ≤ c) (hd' : d' ≤ c) (hD : 0 ≤ D) (cmp : d'-D ≤ d) :
    payoff p c d' - D ≤ payoff p c d := by
  have hw : 0 ≤ activeWeight p c := by unfold activeWeight; split <;> positivity
  have := ker_down hc hd hd' hw hD cmp
  unfold payoff
  have el : 0 < ell := by norm_num [ell]
  apply (le_div_iff₀ el).2
  rw [sub_mul, div_mul_cancel₀ _ el.ne']
  linarith only [this]

private theorem plateau {c : ℝ} (hc : 0 < c) {L H : ℝ}
    (l1 : 1 ≤ L) (lt : L ≤ T) (h1 : 1 ≤ H) (ht : H ≤ T)
    (sum : L+H = 14/5) :
    kernelArea c (5/7*c*L) (5/7*c) =
      c*(10/7-2/T+5/7*log (L*H/T)) := by
  have w : 0 < 5/7*c := by positivity
  have a : (5/7*c*L)/(5/7*c) = L := by field_simp [hc.ne']
  have b : (2*c - 5/7*c*L)/(5/7*c) = H := by
    apply (div_eq_iff w.ne').2
    linear_combination -(5/7*c)*sum
  rw [kernelArea,if_pos w]
  simp only [cutLow,cutHigh,clipBand,a,b,min_eq_right lt,min_eq_right ht,
    max_eq_right l1,max_eq_right h1,lowPrimitive,middlePrimitive,highPrimitive,log_one,mul_zero,
    sub_zero]
  have Lp : 0 < L := zero_lt_one.trans_le l1
  have Hp : 0 < H := zero_lt_one.trans_le h1
  have Tp : 0 < T := by norm_num [T]
  rw [log_div (mul_pos Lp Hp).ne' Tp.ne',log_mul Lp.ne' Hp.ne']
  have l : L*L⁻¹ = 1 := mul_inv_cancel₀ Lp.ne'
  have k : L*H⁻¹ = (14/5)*H⁻¹ - 1 := by
    calc
      _ = ((14/5)-H)*H⁻¹ := by rw [show L=(14/5)-H by linarith only [sum]]
      _ = _ := by rw [sub_mul,mul_inv_cancel₀ Hp.ne']
  rw [div_eq_mul_inv]
  linear_combination (5/7*c)*l - (5/7*c)*k 

private theorem lowerLog {t x : ℝ} (e : (1+x)/(1-x)=t) (hp : 0 ≤ x) (h1 : x<1) :
    2*x ≤ log t := by
  have h := Real.sum_range_le_log_div hp h1 1
  simp [e] at h
  linarith only [h]

private theorem upperS : S ≤ (0.071923:ℝ) := by
  have h := Real.log_div_le_sum_range_add (x:=1/7) (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at h
  unfold S
  linarith only [h]

private theorem active_ref8 {p : ℕ} {c : ℝ} (hc : 0 < c) (act : p ≠ 2 ∧ log p < c) :
    (0.710:ℝ)*c ≤ payoff p c (7/8*c) := by
  have ce : 5/7*c*(49/40) = 7/8*c := by ring
  have k := plateau hc (L:=49/40) (H:=63/40)
    (by norm_num) (by norm_num [T]) (by norm_num) (by norm_num [T]) (by norm_num)
  rw [ce] at k
  have l := lowerLog (t:=343/320) (x:=23/663) (by norm_num) (by norm_num) (by norm_num)
  unfold payoff activeWeight
  rw [if_pos act,k]
  norm_num [T,ell] at *
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4/9)).2
  have s := upperS
  nlinarith only [mul_le_mul_of_nonneg_right l hc.le,mul_le_mul_of_nonneg_right s hc.le,hc]

private theorem active_ref16 {p : ℕ} {c : ℝ} (hc : 0 < c) (act : p ≠ 2 ∧ log p < c) :
    (0.729:ℝ)*c ≤ payoff p c (15/16*c) := by
  have ce : 5/7*c*(21/16) = 15/16*c := by ring
  have k := plateau hc (L:=21/16) (H:=119/80)
    (by norm_num) (by norm_num [T]) (by norm_num) (by norm_num [T]) (by norm_num)
  rw [ce] at k
  have l := lowerLog (t:=833/768) (x:=65/1601) (by norm_num) (by norm_num) (by norm_num)
  unfold payoff activeWeight
  rw [if_pos act,k]
  norm_num [T,ell] at *
  apply (le_div_iff₀ (by norm_num : (0:ℝ) < 4/9)).2
  have s := upperS
  nlinarith only [mul_le_mul_of_nonneg_right l hc.le,mul_le_mul_of_nonneg_right s hc.le,hc]

theorem odd_payoff_marked {p : ℕ} {c d : ℝ} (hp : p ≠ 2) (hL : 0 ≤ log p)
    (hc : 0 < c) (hd : d ≤ c) (firstCoeff : c-log p ≤ d) (zeroFlag : Bool) :
    (if zeroFlag then (0.710:ℝ) else 0.729)*c -
      (if c < (if zeroFlag then (8:ℝ) else 16)*log p then log p else 0)
      ≤ payoff p c d := by
  by_cases h : log p < c
  · have act := And.intro hp h
    cases zeroFlag
    · simp only [Bool.false_eq_true,if_false]
      by_cases fail : c < 16*log p
      · rw [if_pos fail]
        have v := payoff_down (p:=p) hc.le hd (show 15/16*c ≤ c by linarith only [hc]) hL
          (show 15/16*c-log p ≤ d by linarith only [hc,firstCoeff])
        linarith only [active_ref16 hc act,v]
      · rw [if_neg fail]
        have v := payoff_down (p:=p) (D:=0) hc.le hd (show 15/16*c ≤ c by linarith only [hc]) le_rfl
          (show 15/16*c-0 ≤ d by linarith only [firstCoeff,le_of_not_gt fail])
        linarith only [active_ref16 hc act,v]
    · simp only [if_true]
      by_cases fail : c < 8*log p
      · rw [if_pos fail]
        have v := payoff_down (p:=p) hc.le hd (show 7/8*c ≤ c by linarith only [hc]) hL
          (show 7/8*c-log p ≤ d by linarith only [hc,firstCoeff])
        linarith only [active_ref8 hc act,v]
      · rw [if_neg fail]
        have v := payoff_down (p:=p) (D:=0) hc.le hd (show 7/8*c ≤ c by linarith only [hc]) le_rfl
          (show 7/8*c-0 ≤ d by linarith only [firstCoeff,le_of_not_gt fail])
        linarith only [active_ref8 hc act,v]
  · have positiveL : 0 < log p := hc.trans_le (le_of_not_gt h)
    have inactive : ¬ (p ≠ 2 ∧ log p < c) := fun hn => h hn.2
    unfold payoff activeWeight
    rw [if_neg inactive]
    simp only [kernelArea,lt_irrefl,if_false,mul_zero,sub_zero]
    rw [mul_div_cancel_left₀ _ (by norm_num [ell] : ell ≠ 0)]
    cases zeroFlag
    · simp only [Bool.false_eq_true,if_false]
      rw [if_pos (show c < 16*log p by linarith only [positiveL,le_of_not_gt h])]
      exact le_min (by linarith only [hc,le_of_not_gt h]) (by linarith only [hc,firstCoeff])
    · simp only [if_true]
      rw [if_pos (show c < 8*log p by linarith only [positiveL,le_of_not_gt h])]
      exact le_min (by linarith only [hc,le_of_not_gt h]) (by linarith only [hc,firstCoeff])

theorem odd_payoff_ordinary {p : ℕ} {d D : ℝ} (hL : 0 ≤ log p) (hD : 0 ≤ D)
    (firstCoeff : -D ≤ d) :
    -D ≤ payoff p 0 d := by
  have inactive : ¬ (p ≠ 2 ∧ log p < 0) := fun hn => hL.not_gt hn.2
  unfold payoff activeWeight
  rw [if_neg inactive]
  simp only [kernelArea,lt_irrefl,if_false,mul_zero,sub_zero]
  rw [mul_div_cancel_left₀ _ (by norm_num [ell] : ell ≠ 0)]
  exact le_min (neg_nonpos.mpr hD) firstCoeff

end StrongRudin.SpectralSlice

namespace StrongRudin.FixedPivot.OddHandoff
open Real Finset StrongRudin.Archimedean
variable {F : Type*} [Field F] [CharZero F]

/-- Additive, real-valued local orders on nonzero arguments; no condition on
the formal value at zero is used. -/
structure RealOrder (F : Type*) [Field F] where
  ν : F → ℝ
  mul : ∀ {a b : F}, a ≠ 0 → b ≠ 0 → ν (a*b) = ν a+ν b
  neg : ∀ a : F, ν (-a) = ν a
  tri : ∀ {a b : F}, a+b ≠ 0 → min (ν a) (ν b) ≤ ν (a+b)
  two : ν 2 = 0

namespace RealOrder
variable (V : RealOrder F)

omit [CharZero F] in
theorem one : V.ν 1 = 0 := by
  have t := V.mul (a:=1) (b:=1) one_ne_zero one_ne_zero
  rw [one_mul] at t
  linarith only [t]

omit [CharZero F] in
theorem power {x : F} (hx : x ≠ 0) (k : ℕ) : V.ν (x^k) = k*V.ν x := by
  induction k with
  | zero => simp [V.one]
  | succ k ih => rw [pow_succ,V.mul (pow_ne_zero _ hx) hx,ih,Nat.cast_succ]; ring

omit [CharZero F] in
theorem sub_bound {r s : F} (h : r-s ≠ 0) : min (V.ν r) (V.ν s) ≤ V.ν (r-s) := by
  simpa only [V.neg,sub_eq_add_neg] using V.tri (a:=r) (b:=-s) (by rwa [← sub_eq_add_neg])

omit [CharZero F] in
theorem sub_from_higher {r s : F} (_hr : r ≠ 0) (hs : s ≠ 0) (h : V.ν s < V.ν r) :
    V.ν (r-s) = V.ν s := by
  have ne : r-s ≠ 0 := sub_ne_zero.mpr (fun e => h.ne (congrArg V.ν e.symm))
  have b := V.sub_bound ne
  rw [min_eq_right h.le] at b
  have h2 := V.sub_bound (r:=r) (s:=r-s) (by rwa [show r-(r-s)=s by ring])
  rw [show r-(r-s)=s by ring] at h2
  by_contra! no
  have yes : V.ν s < V.ν (r-s) := lt_of_le_of_ne b (Ne.symm no)
  exact (not_lt_of_ge h2) (lt_min h yes)

omit [CharZero F] in
theorem sub_eq_min {r s : F} (hr : r ≠ 0) (hs : s ≠ 0) (h : V.ν r ≠ V.ν s) :
    V.ν (r-s) = min (V.ν r) (V.ν s) := by
  obtain h|h := lt_or_gt_of_ne h
  · rw [show r-s=-(s-r) by ring,V.neg,V.sub_from_higher hs hr h,min_eq_left h.le]
  · rw [V.sub_from_higher hr hs h,min_eq_right h.le]

theorem j_order {j : F} (hj : j^2 = -1) : V.ν j = 0 := by
  have jn : j ≠ 0 := by intro h; rw [h,zero_pow (by decide : (2:ℕ)≠0)] at hj; simp at hj
  have t := V.power jn 2
  rw [hj,V.neg,V.one] at t
  norm_num at t
  linarith only [t]

theorem root_separation {j s : F} (hj : j^2 = -1) (hs : s ≠ 0) :
    V.ν (s-(-s))=V.ν s ∧ V.ν (s-j*s)=V.ν s ∧ V.ν (s-(-(j*s)))=V.ν s := by
  have jn : j ≠ 0 := by intro h; rw [h,zero_pow (by decide : (2:ℕ)≠0)] at hj; simp at hj
  have u : (1-j)^2 = -((2:F)*j) := by linear_combination hj
  have v : (1+j)^2 = (2:F)*j := by linear_combination hj
  have nz : ((2:F)*j) ≠ 0 := mul_ne_zero (by norm_num) jn
  have um : 1-j ≠ 0 := by intro h; rw [h,zero_pow (by decide : (2:ℕ)≠0)] at u; exact nz (by simpa using u.symm)
  have vp : 1+j ≠ 0 := by intro h; rw [h,zero_pow (by decide : (2:ℕ)≠0)] at v; exact nz v.symm
  have neg := V.power um 2
  have pos := V.power vp 2
  rw [u,V.neg,V.mul (by norm_num : (2:F)≠0) jn,V.two,V.j_order hj,zero_add] at neg
  rw [v,V.mul (by norm_num : (2:F)≠0) jn,V.two,V.j_order hj,zero_add] at pos
  have hm : V.ν (1-j)=0 := by norm_num at neg; linarith only [neg]
  have hp : V.ν (1+j)=0 := by norm_num at pos; linarith only [pos]
  rw [show s-(-s)=2*s by ring, show s-j*s=(1-j)*s by ring,
      show s-(-(j*s))=(1+j)*s by ring,V.mul (by norm_num : (2:F)≠0) hs,
      V.mul um hs,V.mul vp hs,V.two,hm,hp,zero_add]
  exact ⟨rfl,rfl,rfl⟩

/-- Ordered values of the three actual homogeneous coordinates. -/
def values (x : F×F) : ℝ×ℝ×ℝ :=
  (V.ν x.1,V.ν x.2,V.ν (x.2-x.1))

noncomputable def tag3 (a b c : ℝ) : OddCharge.Label :=
  if b<a then .zero else if a<b then .pole else
    if a<c then .one else .ordinary

def width3 (a b c : ℝ) : ℝ := max (max a b) c - min (min a b) c

theorem step_values {j r s : F} (hj : j^2 = -1) (hrs : r^4≠s^4) :
    V.values (stepPair r s) =
      (V.ν (r-j*s)+V.ν (r-(-(j*s))),2*V.ν (r-(-s)),2*V.ν (r-s)) := by
  have factor : (r-s)*(r-(-s))*(r-j*s)*(r-(-(j*s)))=r^4-s^4 := by
    calc
      _ = r^4-r^2*s^2-j^2*r^2*s^2+j^2*s^4 := by ring
      _ = _ := by rw [hj]; ring
  have nz : (r-s)*(r-(-s))*(r-j*s)*(r-(-(j*s)))≠0 :=
    factor.symm ▸ sub_ne_zero.mpr hrs
  have nz1 := left_ne_zero_of_mul nz
  have nz2 := left_ne_zero_of_mul nz1
  have neC := right_ne_zero_of_mul nz
  have neB := right_ne_zero_of_mul nz1
  have neA := left_ne_zero_of_mul nz2
  have neD := right_ne_zero_of_mul nz2
  have first : (stepPair r s).1 = 2*((r-j*s)*(r-(-(j*s)))) := by
    change 2*(r^2+s^2)=_
    linear_combination 2*s^2*hj
  have second : (stepPair r s).2 = (r-(-s))^2 := by change (r+s)^2=_; ring
  have third : (stepPair r s).2 - (stepPair r s).1 = -(r-s)^2 := by
    change (r+s)^2-2*(r^2+s^2)=_; ring
  unfold values
  rw [third,first,second,V.mul (by norm_num : (2:F)≠0) (mul_ne_zero neB neC),
      V.mul neB neC,V.two,zero_add,V.power neD,V.neg,V.power neA]
  norm_num

omit [CharZero F] in
theorem four_root_value_sum {j r s : F} (hj : j^2 = -1) (ne : r^4≠s^4) :
    V.ν (r^4-s^4)=V.ν (r-s)+V.ν (r-(-s))+V.ν (r-j*s)+V.ν (r-(-(j*s))) := by
  have factor : (r-s)*(r-(-s))*(r-j*s)*(r-(-(j*s)))=r^4-s^4 := by
    calc
      _ = r^4-r^2*s^2-j^2*r^2*s^2+j^2*s^4 := by ring
      _ = _ := by rw [hj]; ring
  have nz : (r-s)*(r-(-s))*(r-j*s)*(r-(-(j*s)))≠0 :=
    factor.symm ▸ sub_ne_zero.mpr ne
  have hi := left_ne_zero_of_mul nz
  have lo := left_ne_zero_of_mul hi
  rw [← factor,V.mul hi (right_ne_zero_of_mul nz), V.mul lo (right_ne_zero_of_mul hi),
      V.mul (left_ne_zero_of_mul lo) (right_ne_zero_of_mul lo)]

/-- If the supplied first phase is the unique close one, the other three
difference values are exactly the common root value. -/
theorem aligned_orders {j r s : F} (hj : j^2 = -1) (hs : s ≠ 0)
    (ne : r^4 ≠ s^4) (cover : V.ν s < V.ν (r-s)) :
    V.ν (r-(-s))=V.ν s ∧ V.ν (r-j*s)=V.ν s ∧ V.ν (r-(-(j*s)))=V.ν s ∧
    V.ν (r-s) = V.ν (r^4-s^4)-3*V.ν s := by
  obtain ⟨a,b,c⟩ := V.root_separation hj hs
  have U (t : F) (e : V.ν (s-t)=V.ν s) (ht : s-t ≠ 0) : V.ν (r-t)=V.ν s := by
    have hrs : r-s ≠ 0 := by intro h; apply ne; rw [sub_eq_zero.mp h]
    rw [show r-t=(r-s)-(-(s-t)) by ring,
        V.sub_from_higher hrs (neg_ne_zero.mpr ht) (by rwa [V.neg,e]),V.neg,e]
  have n0 : s-(-s) ≠ 0 := by rw [show s-(-s)=2*s by ring]; exact mul_ne_zero (by norm_num) hs
  have n1 : s-j*s ≠ 0 := by
    intro h
    have h' : (1-j)*s=0 := by rwa [show (1-j)*s=s-j*s by ring]
    have w : j=1 := (sub_eq_zero.mp ((mul_eq_zero.mp h').resolve_right hs)).symm
    rw [w,one_pow] at hj
    exact (by norm_num : (1:F)≠ -1) hj
  have n2 : s-(-(j*s)) ≠ 0 := by
    intro h
    have h' : (1+j)*s=0 := by rwa [show (1+j)*s=s-(-(j*s)) by ring]
    have w : j= -1 := by linear_combination (mul_eq_zero.mp h').resolve_right hs
    rw [w,neg_sq,one_pow] at hj
    exact (by norm_num : (1:F)≠ -1) hj
  have A := U (-s) a n0
  have B := U (j*s) b n1
  have C := U (-(j*s)) c n2
  refine ⟨A,B,C,?_⟩
  have eq := V.four_root_value_sum hj ne
  linarith only [A,B,C,eq]

omit [CharZero F] in
theorem first_near_phase_exists {j r s : F} (hj : j^2 = -1) (ne : r^4 ≠ s^4)
    (active : 4*V.ν s < V.ν (r^4-s^4)) :
    V.ν s < V.ν (r-s) ∨ V.ν s < V.ν (r-(-s)) ∨
      V.ν s < V.ν (r-j*s) ∨ V.ν s < V.ν (r-(-(j*s))) := by
  have e := V.four_root_value_sum hj ne
  by_contra! no
  obtain ⟨A,B,C,D⟩ := no
  linarith only [active,e,A,B,C,D]

def phaseS (j s : F) (i : Fin 4) : F :=
  ![s,-s,j*s,-(j*s)] i

omit [CharZero F] in
theorem phase_pow {j s : F} (hj : j^2 = -1) (i : Fin 4) :
    (phaseS j s i)^4 = s^4 := by
  have j4 : j^4=1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,hj]; ring
  have neg4 (a : F) : (-a)^4=a^4 := by ring
  fin_cases i <;> simp [phaseS,mul_pow,j4,neg4]

theorem phase_order {j s : F} (hj : j^2 = -1) (hs : s ≠ 0) (i : Fin 4) :
    V.ν (phaseS j s i) = V.ν s := by
  have jn : j ≠ 0 := by intro h; rw [h,zero_pow (by decide : (2:ℕ)≠0)] at hj; simp at hj
  fin_cases i <;> simp [phaseS,V.neg,V.mul jn hs,V.j_order hj]

noncomputable def localFlag (z : F×F) : OddCharge.Label :=
  tag3 (V.values z).1 (V.values z).2.1 (V.values z).2.2

def localWidth (z : F×F) : ℝ :=
  width3 (V.values z).1 (V.values z).2.1 (V.values z).2.2

noncomputable def labelDepth (z : F×F) : OddCharge.Label×ℝ :=
  (V.localFlag z,V.localWidth z)

set_option linter.unusedSimpArgs false in
theorem aligned_phases {j r s : F} (hj : j^2 = -1) (hs : s≠0)
    (ne : r^4≠s^4) (active : V.ν s < V.ν (r-s)) (i : Fin 4) :
    V.labelDepth (stepPair r (phaseS j s i)) =
      let w := V.ν (r-s)-V.ν s
      ![(OddCharge.Label.one,2*w),(.pole,2*w),(.zero,w),(.zero,w)] i := by
  obtain ⟨A,B,C,_⟩ := V.aligned_orders hj hs ne active
  have hjs : j*(j*s)= -s := by linear_combination s*hj
  have hnj : j*(-(j*s))=s := by linear_combination -s*hj
  have k := V.step_values hj (ne.trans_eq (phase_pow hj i).symm)
  unfold labelDepth localFlag localWidth
  rw [k]
  let a := V.ν (r-s)
  let b := V.ν s
  change b < a at active

  have L : 2*b < 2*a := by linarith only [active]
  have LH : 2*b < b+a := by linarith only [active]
  have HR : 2*b < a+b := by linarith only [active]
  have t : b+b=2*b := by ring
  rw [sub_neg_eq_add] at A C
  have B' : V.ν (r-j*s)=b := B
  fin_cases i
  · simp [phaseS,A,B',C,tag3,width3,← show a=V.ν (r-s) from rfl,
      ← show b=V.ν s from rfl,t,L,not_lt_of_ge L.le,max_eq_right L.le,min_eq_left L.le]
    ring
  · simp [phaseS,A,B',C,mul_neg,tag3,width3,← show a=V.ν (r-s) from rfl,
      ← show b=V.ν s from rfl,t,L,not_lt_of_ge L.le,max_eq_right L.le,min_eq_left L.le]
    rw [max_eq_left L.le]; ring
  · simp [phaseS,A,B',C,hjs,tag3,width3,← show a=V.ν (r-s) from rfl,
      ← show b=V.ν s from rfl,LH,not_lt_of_ge LH.le,max_eq_left LH.le,min_eq_right LH.le]
    ring
  · simp [phaseS,A,B',C,hjs,hnj,mul_neg,tag3,width3,← show a=V.ν (r-s) from rfl,
      ← show b=V.ν s from rfl,HR,not_lt_of_ge HR.le,max_eq_left HR.le,min_eq_right HR.le]
    ring

omit [CharZero F] in
theorem phase_ne {j s : F} (hj : j^2 = -1) (hs : s ≠ 0) (i : Fin 4) :
    phaseS j s i ≠ 0 :=
  fun h => (pow_ne_zero 4 hs) (by rw [← phase_pow hj i,h, zero_pow (by decide : (4:ℕ)≠0)])

theorem unmarked_phases {j r s : F} (hj : j^2 = -1) (hr : r ≠ 0) (hs : s ≠ 0)
    (ne : r^4 ≠ s^4)
    (inactive : V.ν r ≠ V.ν s ∨ V.ν (r^4-s^4) ≤ 4*V.ν s) (i : Fin 4) :
    V.labelDepth (stepPair r (phaseS j s i)) = (.ordinary,0) := by
  let t := phaseS j s i
  have ts : V.ν t = V.ν s := V.phase_order hj hs i
  have tn : t ≠ 0 := phase_ne hj hs i
  have nt : r^4≠t^4 := ne.trans_eq (phase_pow hj i).symm
  have neDiff (k : Fin 4) : r-phaseS j t k ≠ 0 :=
    sub_ne_zero.mpr (fun h => nt (by rw [h,phase_pow hj]))
  have H (k : Fin 4) : V.ν (r-phaseS j t k) = min (V.ν r) (V.ν s) := by
    by_cases u : V.ν r=V.ν s
    · have low (l : Fin 4) : V.ν s ≤ V.ν (r-phaseS j t l) := by
        have h := V.sub_bound (neDiff l)
        rwa [V.phase_order hj tn,ts,u,min_self] at h
      have q := V.four_root_value_sum hj nt
      have dt : r^4-t^4=r^4-s^4 := by rw [show t^4=s^4 from phase_pow hj i]
      have hi := inactive.resolve_left (by simp [u])
      rw [← dt] at hi
      simp only [sub_neg_eq_add] at q
      have A := low 0
      have B := low 1
      have C := low 2
      have D := low 3
      simp [phaseS] at A B C D
      rw [u,min_self]
      fin_cases k <;> simp [phaseS] <;> linarith only [hi,q,A,B,C,D]
    · have x := V.sub_eq_min hr (phase_ne hj tn k)
          (show V.ν r ≠ V.ν (phaseS j t k) by rwa [V.phase_order hj tn,ts])
      rwa [V.phase_order hj tn,ts] at x
  have A := H 0
  have B := H 1
  have C := H 2
  have D := H 3
  simp [phaseS] at A B C D
  unfold labelDepth localFlag localWidth
  rw [show phaseS j s i=t from rfl,V.step_values hj nt,sub_neg_eq_add,sub_neg_eq_add,A,B,C,D]
  change ((tag3 (_+_) (2*_) (2*_)),width3 (_+_) (2*_) (2*_))=_
  rw [← two_mul]
  simp [tag3,width3]

omit [CharZero F] in
theorem phase_rebase {j s : F} (hj : j^2 = -1) (f : F → ℝ) (i : Fin 4) :
    phases j f (phaseS j s i) = phases j f s := by
  have js : j*(j*s)= -s := by linear_combination s*hj
  fin_cases i <;> simp [phases,phaseS,mul_neg,js] <;> ring

noncomputable def successor (z : OddCharge.Label×ℝ) (i : Fin 4) : OddCharge.Label×ℝ :=
  if z.1=.one then ![(OddCharge.Label.one,2*z.2),(.pole,2*z.2),(.zero,z.2),(.zero,z.2)] i
  else (.ordinary,0)

theorem four_actual_outcomes {j r s : F} (hj : j^2 = -1) (hr : r ≠ 0) (hs : s ≠ 0)
    (ne : r^4 ≠ s^4) :
    ∃ k : Fin 4, ∀ i : Fin 4,
      V.labelDepth (stepPair r (phaseS j (phaseS j s k) i)) =
        successor (V.labelDepth (r^4,s^4)) i := by
  have na := V.power hr 4
  have nb := V.power hs 4
  norm_num at na nb
  have nm : V.ν (s^4-r^4) = V.ν (r^4-s^4) := by
    rw [show s^4-r^4=-(r^4-s^4) by ring,V.neg]
  by_cases eq : V.ν r=V.ν s
  · by_cases gt : 4*V.ν s < V.ν (r^4-s^4)
    · have he : V.labelDepth (r^4,s^4) = (.one,V.ν (r^4-s^4)-4*V.ν s) := by
        unfold labelDepth localFlag localWidth values
        simp [tag3,width3,na,nb,nm,eq,gt,max_eq_right gt.le,min_eq_left gt.le]
      have t := V.first_near_phase_exists hj ne gt
      obtain ⟨k, hk⟩ : ∃ k : Fin 4, V.ν s < V.ν (r-phaseS j s k) := by
        rcases t with h|h|h|h
        · exact ⟨0,h⟩
        · exact ⟨1,h⟩
        · exact ⟨2,h⟩
        · exact ⟨3,h⟩
      let z := phaseS j s k
      have zpow : z^4=s^4 := phase_pow hj k
      have zv : V.ν z=V.ν s := V.phase_order hj hs k
      have zn : z≠0 := phase_ne hj hs k
      have n : r^4≠z^4 := ne.trans_eq zpow.symm
      have zact : V.ν z < V.ν (r-z) := by rwa [zv]
      have wd : V.ν (r-z)-V.ν z = V.ν (r^4-s^4)-4*V.ν s := by
        have h := (V.aligned_orders hj zn n zact).2.2.2
        rw [zpow,zv] at h
        linarith only [h,zv]
      refine ⟨k,fun i => ?_⟩
      rw [he,successor,if_pos rfl]
      have w := V.aligned_phases hj zn n zact i
      simpa only [wd] using w
    · have no : (V.labelDepth (r^4,s^4)).1 ≠ .one := by
        simp [labelDepth,localFlag,values,tag3,na,nb,nm,eq,gt]
      refine ⟨0,fun i => ?_⟩
      rw [successor,if_neg no]
      exact V.unmarked_phases hj hr hs ne (Or.inr (le_of_not_gt gt)) i
  · have no : (V.labelDepth (r^4,s^4)).1 ≠ .one := by
      obtain h|h := lt_or_gt_of_ne eq
      · have H : 4*V.ν r < 4*V.ν s := by linarith only [h]
        simp [labelDepth,localFlag,values,tag3,na,nb,H,not_lt_of_ge H.le]
      · have H : 4*V.ν s < 4*V.ν r := by linarith only [h]
        simp [labelDepth,localFlag,values,tag3,na,nb,H]
    refine ⟨0,fun i => ?_⟩
    rw [successor,if_neg no]
    exact V.unmarked_phases hj hr hs ne (Or.inl eq) i

end RealOrder
end StrongRudin.FixedPivot.OddHandoff

namespace StrongRudin.FixedPivot.OddHandoff
open Real Finset StrongRudin.Archimedean
variable {F P : Type*} [Field F] [CharZero F]
open RealOrder

omit [CharZero F] in
theorem finite_phases (j s : F) (f : F → ℝ) :
    phases j f s = (∑ i : Fin 4, f (phaseS j s i))/4 := by
  simp [phases,phaseS,Fin.sum_univ_four]

private theorem outputNZ {r s : F} (h : r^4 ≠ s^4) :
    (stepPair r s).1 ≠ 0 ∧ (stepPair r s).2 ≠ 0 ∧
      (stepPair r s).1 ≠ (stepPair r s).2 := by
  refine ⟨?_,?_,?_⟩
  · intro e
    change 2*(r^2+s^2)=0 at e
    rcases mul_eq_zero.mp e with two|e
    · norm_num at two
    · apply h
      calc
        r^4 = (r^2)^2 := by ring
        _ = (-(s^2))^2 := by rw [show r^2= -(s^2) by linear_combination e]
        _ = s^4 := by ring
  · intro e
    change (r+s)^2=0 at e
    have q : r+s=0 := by by_contra hn; exact pow_ne_zero 2 hn e
    have zz : r= -s := by linear_combination q
    apply h
    rw [zz]
    ring
  · intro e
    change 2*(r^2+s^2)=(r+s)^2 at e
    have o : (r-s)^2=0 := by linear_combination e
    have q : r-s=0 := by by_contra hn; exact pow_ne_zero 2 hn o
    have hh := sub_eq_zero.mp q
    exact h (by rw [hh])

variable {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

/-- The exact final field pair, with the original second reference roots
selected at the actual first phase, not at a fixed representative. -/
def leafPair (D : Lifts F n x) (u : PivotChoice) (k : Fin 4)
    (m : Fin 4 → Fin 4) (i j : Fin 4) : F×F :=
  let p := liftIndex u
  let t := phaseS D.j (phaseS D.j (D.s p) k) i
  stepPair (D.r' p t) (phaseS D.j (phaseS D.j (D.s' p t) (m i)) j)

omit [CharZero F] in
/-- Exact reindexing of the original double phase sum for any choices of
its two bases; even at a repeated flag there remain sixteen ordered terms. -/
theorem leafPair_mean (D : Lifts F n x) (u : PivotChoice) (f : F×F → ℝ)
    (k : Fin 4) (m : Fin 4 → Fin 4) :
    (let p := liftIndex u
     phases D.j (fun t => phases D.j (fun s => f (stepPair (D.r' p t) s)) (D.s' p t)) (D.s p)) =
        (∑ i : Fin 4, ∑ j : Fin 4, f (leafPair D u k m i j))/16 := by
  let p := liftIndex u
  let g := fun t => phases D.j (fun s => f (stepPair (D.r' p t) s)) (D.s' p t)
  change phases D.j g (D.s p) = _
  rw [← phase_rebase D.j_sq g k,finite_phases]
  have sub (i : Fin 4) :
      g (phaseS D.j (phaseS D.j (D.s p) k) i) =
        (∑ j : Fin 4, f (leafPair D u k m i j))/4 := by
    let t := phaseS D.j (phaseS D.j (D.s p) k) i
    change phases D.j (fun s => f (stepPair (D.r' p t) s)) (D.s' p t) = _
    rw [← phase_rebase D.j_sq (fun s => f (stepPair (D.r' p t) s)) (m i),finite_phases]
    rfl
  rw [Finset.sum_congr rfl (fun i _ => sub i)]
  simp only [Fin.sum_univ_four]
  ring

/-- Classifies all sixteen leaves of the SAME nested lifts used in oddRow.
The only start conditions are the actual nonzero, distinct initial pair. -/
theorem actual_leaf_chart (D : Lifts F n x) (u : PivotChoice) (V : RealOrder F)
    (nz1 : (fieldPair x D.z (liftIndex u)).1 ≠ 0)
    (nz2 : (fieldPair x D.z (liftIndex u)).2 ≠ 0)
    (nd : (fieldPair x D.z (liftIndex u)).1 ≠ (fieldPair x D.z (liftIndex u)).2) :
    ∃ (k : Fin 4) (m : Fin 4 → Fin 4), ∀ i j,
      V.labelDepth (leafPair D u k m i j) =
        successor (successor (V.labelDepth (fieldPair x D.z (liftIndex u))) i) j := by
  let p := liftIndex u
  have rn : D.r p ≠ 0 := by
    intro z; apply nz1
    rw [← D.r_pow p,z,zero_pow (by decide : (4:ℕ)≠0)]
  have sn : D.s p ≠ 0 := by
    intro z; apply nz2
    rw [← D.s_pow p,z,zero_pow (by decide : (4:ℕ)≠0)]
  have ne : (D.r p)^4 ≠ (D.s p)^4 := by rw [D.r_pow p,D.s_pow p]; exact nd
  obtain ⟨k,hk⟩ := V.four_actual_outcomes D.j_sq rn sn ne
  let t := fun i : Fin 4 => phaseS D.j (phaseS D.j (D.s p) k) i
  have C (i : Fin 4) : ∃ k' : Fin 4, ∀ j,
      V.labelDepth (stepPair (D.r' p (t i)) (phaseS D.j (phaseS D.j (D.s' p (t i)) k') j)) =
        successor (V.labelDepth (stepPair (D.r p) (t i))) j := by
    have hpow : (t i)^4 = (fieldPair x D.z p).2 := by
      unfold t
      rw [phase_pow D.j_sq,phase_pow D.j_sq,D.s_pow p]
    have ne' : (D.r p)^4 ≠ (t i)^4 := by rw [hpow,D.r_pow p]; exact nd
    obtain ⟨a,b,c⟩ := outputNZ ne'
    have rpow := D.r'_pow p (t i) hpow
    have spow := D.s'_pow p (t i) hpow
    have rr : D.r' p (t i) ≠ 0 := by
      intro z; apply a
      rw [← rpow,z,zero_pow (by decide : (4:ℕ)≠0)]
    have ss : D.s' p (t i) ≠ 0 := by
      intro z; apply b
      rw [← spow,z,zero_pow (by decide : (4:ℕ)≠0)]
    obtain ⟨k',H⟩ := V.four_actual_outcomes D.j_sq rr ss (by rwa [rpow,spow])
    refine ⟨k',fun j => ?_⟩
    convert H j using 1
    rw [rpow,spow]
  choose m hm using C
  refine ⟨k,m,fun i j => ?_⟩
  change V.labelDepth (stepPair (D.r' p (t i))
      (phaseS D.j (phaseS D.j (D.s' p (t i)) (m i)) j)) = _
  rw [hm i j,hk i,D.r_pow p,D.s_pow p]

end StrongRudin.FixedPivot.OddHandoff

namespace StrongRudin.FixedPivot.OddHandoff
open Real Finset
open OddCharge

private def nextTag (l : Label) (i : Fin 4) : Label :=
  if l = .one then ![Label.one,.pole,.zero,.zero] i else .ordinary

private def widen (l : Label) (i : Fin 4) : ℕ :=
  if l = .one then ![2,2,1,1] i else 0

def firstOrdinaryIndex (l : Label) (w e : ℕ) : ℕ :=
  match l with
  | .zero | .pole => raiseIndex w e
  | .ordinary | .one => e

def quarterLeaf (l : Label) (w e : ℕ) : Fin 4 → ℕ :=
  fun i =>
    match nextTag l i with
    | .ordinary => ordCost (firstOrdinaryIndex l w e)
    | .zero => markZero (widen l i*w)
    | .one | .pole => markOther (widen l i*w)

theorem quarterLeaf_sum (l : Label) (w e : ℕ) :
    (∑ i : Fin 4, quarterLeaf l w e i) = lastFour l w e := by
  rw [Fin.sum_univ_four]
  cases l <;> simp [quarterLeaf,nextTag,widen,firstOrdinaryIndex,lastFour] <;> omega

def quarterPath (l : Label) (w e : ℕ) (i j : Fin 4) : ℕ :=
  quarterLeaf (nextTag l i) (widen l i*w) (firstOrdinaryIndex l w e) j

theorem quarterPath_sum (l : Label) (w e : ℕ) :
    (∑ i : Fin 4, ∑ j : Fin 4, quarterPath l w e i j) = twoStep l w e := by
  simp only [quarterPath,quarterLeaf_sum]
  rw [Fin.sum_univ_four]
  cases l <;> simp [nextTag,widen,firstOrdinaryIndex,lastFour,twoStep] <;> omega

noncomputable def widthAt (l : Label) (w : ℝ) (i : Fin 4) : ℝ := widen l i*w

noncomputable def pathWidth (l : Label) (w : ℝ) (i j : Fin 4) : ℝ :=
  widthAt (nextTag l i) (widthAt l w i) j

def pathFlag (l : Label) (i j : Fin 4) : Label := nextTag (nextTag l i) j

noncomputable def flagBonus (l : Label) : ℝ :=
  match l with
  | .ordinary => 0
  | .zero => 0.710-2/3
  | .one | .pole => 0.729-2/3

noncomputable def pathBonus (l : Label) (w : ℝ) (i j : Fin 4) : ℝ :=
  flagBonus (pathFlag l i j) * pathWidth l w i j

theorem pathBonus_sum (l : Label) (w : ℝ) :
    (∑ i : Fin 4, ∑ j : Fin 4, pathBonus l w i j)/16 =
      0.042*(if l = .one then w else 0) := by
  simp only [Fin.sum_univ_four]
  cases l <;> simp [pathBonus,pathWidth,pathFlag,flagBonus,nextTag,widthAt,widen]
  norm_num
  ring

/-- This is exactly the quarter-unit ordinary charge when the final
tame index is 1, 2, or 4. -/
theorem ordCost_real {e : ℕ} (he : e=1 ∨ e=2 ∨ e=4) :
    (ordCost e:ℝ)/4 = 1-(e:ℝ)⁻¹ := by
  rcases he with rfl|rfl|rfl <;> norm_num [ordCost]

variable {F P : Type*} [Field F]

/-- Canonical same-place net payoff for one actual final flag.
The first coefficient hypothesis is imposed on the literal Z.d, not
on a surrogate independently supplied to the kernel. -/
theorem oddNetAt_flag {p : ℕ} (odd : p ≠ 2) {L w d : ℝ} (hL : 0 < L)
    (log_eq : log p=L) (l : Label) (hl : l ≠ .ordinary)
    (hw : 0 < w) (hd : d≤w*L) (firstCoeff : w*L-L ≤ d) :
    flagBonus l*(w*L) -
        (if w < (if l=.zero then (8:ℝ) else 16) then L else 0) ≤
      SpectralSlice.payoff p (w*L) d - 2*(w*L/3) := by
  have hc : 0 < w*L := mul_pos hw hL
  have t := SpectralSlice.odd_payoff_marked (p:=p) odd
    (by rw [log_eq]; exact hL.le) hc hd (by rwa [log_eq]) (decide (l=.zero))
  rw [log_eq] at t
  have hh (m : ℝ) : w*L < m*L ↔ w<m := mul_lt_mul_iff_left₀ hL
  cases l <;> simp [flagBonus,hh] at t ⊢
  · exact (hl rfl).elim
  all_goals linarith only [t]

/-- An actual ordinary final flag subtracts precisely its valuation loss. -/
theorem oddNetAt_ordinary {p : ℕ} {d loss : ℝ} (hL : 0 ≤ log p)
    (hl : 0 ≤ loss) (dlo : -loss ≤ d) :
    0-loss ≤ SpectralSlice.payoff p 0 d - 2*((0:ℝ)/3) := by
  simpa only [zero_sub,zero_div,mul_zero,sub_zero] using
    (SpectralSlice.odd_payoff_ordinary (p:=p) hL hl dlo)

private theorem ordinary_qtr {p : ℕ} {d L : ℝ} {e : ℕ} (log_eq : log p=L)
    (hL : 0 < L) (he : e=1 ∨ e=2 ∨ e=4) (h : ((e:ℝ)⁻¹-1)*L ≤ d) :
    -(ordCost e:ℝ)/4*L ≤ SpectralSlice.payoff p 0 d - 2*((0:ℝ)/3) := by
  have hnon : 0 ≤ (ordCost e:ℝ)/4*L := by positivity
  have eq := ordCost_real he
  have bound : -((ordCost e:ℝ)/4*L) ≤ d := by rw [eq]; linarith only [h]
  simpa only [zero_sub,neg_div,neg_mul] using oddNetAt_ordinary
    (p:=p) (by rw [log_eq]; exact hL.le) hnon bound

theorem row_model_sum {L w : ℝ} {l : Label} {cost : ℕ} {g : Fin 4 → Fin 4 → ℝ}
    (hL : 0 ≤ L) (loss : Fin 4 → Fin 4 → ℕ)
    (hleaf : ∀ i j, (pathBonus l w i j-(loss i j:ℝ)/4)*L ≤ g i j)
    (tot : (∑ i : Fin 4, ∑ j : Fin 4, loss i j) ≤ cost) :
    (0.042*(if l = .one then w else 0)-(cost:ℝ)/64)*L ≤
      (∑ i : Fin 4, ∑ j : Fin 4, g i j)/16 := by
  have h := Finset.sum_le_sum (s:= (univ : Finset (Fin 4))) (fun i _ =>
    Finset.sum_le_sum (s:= (univ : Finset (Fin 4))) (fun j _ => hleaf i j))
  simp only [sub_mul,Finset.sum_sub_distrib,← Finset.sum_mul,← Finset.sum_div] at h
  have z : ((∑ i : Fin 4, ∑ j : Fin 4, loss i j):ℝ) ≤ cost := by exact_mod_cast tot
  have zL := mul_le_mul_of_nonneg_right z hL
  have s := congrArg (fun x : ℝ => x*L) (pathBonus_sum l w)
  nlinarith only [h,zL,s]

/-- Integral rows use the exact finite charge from the same odd handoff.
Large-valuation rows can instead take the uniform sixteen charges of four. -/
theorem row_model_integral {L : ℝ} {w e : ℕ} {l : Label} {g : Fin 4 → Fin 4 → ℝ}
    (hL : 0 ≤ L)
    (hleaf : ∀ i j,
      (pathBonus l (w:ℝ) i j-(quarterPath l w e i j:ℝ)/4)*L ≤ g i j) :
    (0.042*(if l = .one then (w:ℝ) else 0)-(twoStep l w e:ℝ)/64)*L ≤
      (∑ i : Fin 4, ∑ j : Fin 4, g i j)/16 :=
  row_model_sum hL (quarterPath l w e) hleaf (le_of_eq (quarterPath_sum ..))

theorem row_model_large {L w : ℝ} {l : Label} {g : Fin 4 → Fin 4 → ℝ}
    (hL : 0 ≤ L)
    (hleaf : ∀ i j,(pathBonus l w i j-1)*L ≤ g i j) :
    (0.042*(if l = .one then w else 0)-1)*L ≤
      (∑ i : Fin 4, ∑ j : Fin 4, g i j)/16 := by
  simpa only [Nat.cast_ofNat,show (64:ℝ)/64=1 by norm_num] using
    (row_model_sum (cost:=64) hL (fun _ _ => 4)
      (by intro i j; simpa only [Nat.cast_ofNat,show (4:ℝ)/4=1 by norm_num] using hleaf i j)
      (by simp))

end StrongRudin.FixedPivot.OddHandoff

namespace StrongRudin.FixedPivot.OddHandoff
open Real Finset StrongRudin.Archimedean
open RealOrder OddCharge
variable {F P : Type*} [Field F] [CharZero F]
variable {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

private theorem successor_model (l : OddCharge.Label) (w : ℝ) (i : Fin 4) :
    successor (l,w) i = (nextTag l i,widthAt l w i) := by
  cases l <;> fin_cases i <;> simp [successor,nextTag,widthAt,widen]

private theorem successor_model_twice (l : OddCharge.Label) (w : ℝ) (i j : Fin 4) :
    successor (successor (l,w) i) j = (pathFlag l i j,pathWidth l w i j) := by
  rw [successor_model,successor_model]
  rfl

omit [CharZero F] in
theorem width_pos_of_flag (V : RealOrder F) {z : F×F}
    (h : V.localFlag z ≠ .ordinary) : 0 < V.localWidth z := by
  unfold localFlag localWidth tag3 width3 at *
  set a := (V.values z).1
  set b := (V.values z).2.1
  set c := (V.values z).2.2
  split_ifs at h with e f g
  · have l := (min_le_left (min a b) c).trans (min_le_right a b)
    have r := (le_max_left a b).trans (le_max_left (max a b) c)
    linarith only [e,l,r]
  · have l := (min_le_left (min a b) c).trans (min_le_left a b)
    have r := (le_max_right a b).trans (le_max_left (max a b) c)
    linarith only [f,l,r]
  · have l := (min_le_left (min a b) c).trans (min_le_left a b)
    have r := le_max_right (max a b) c
    linarith only [g,l,r]
  · exact (h rfl).elim

omit [CharZero F] in
theorem width_zero_of_ordinary (V : RealOrder F) {z : F×F}
    (ne : z.2-z.1 ≠ 0) (h : V.localFlag z = .ordinary) : V.localWidth z = 0 := by
  unfold localFlag localWidth tag3 width3 values at *
  dsimp only at h ⊢
  have E := V.sub_bound (r:=z.2) (s:=z.1) ne

  have e : ¬V.ν z.2 < V.ν z.1 := by intro hl; simp [hl] at h
  have f : ¬V.ν z.1 < V.ν z.2 := by intro hl; simp [e,hl] at h
  have g : ¬V.ν z.1 < V.ν (z.2-z.1) := by intro hl; simp [e,f,hl] at h
  have H : V.ν z.1=V.ν z.2 := le_antisymm (le_of_not_gt e) (le_of_not_gt f)
  have G : V.ν (z.2-z.1)=V.ν z.1 := by rw [H,min_self] at E; linarith only [E,le_of_not_gt g,H]
  rw [← H,G,max_self,min_self,max_self,min_self,sub_self]

def finalOrdinaryIndex (l : OddCharge.Label) (w e : ℕ) (i : Fin 4) : ℕ :=
  firstOrdinaryIndex (nextTag l i) (widen l i*w) (firstOrdinaryIndex l w e)

private theorem ordinary_charge_at {l : OddCharge.Label} {w e : ℕ} {i j : Fin 4}
    (h : pathFlag l i j = .ordinary) :
    quarterPath l w e i j = ordCost (finalOrdinaryIndex l w e i) := by
  unfold quarterPath quarterLeaf finalOrdinaryIndex
  rw [show nextTag (nextTag l i) j = .ordinary from h]

private theorem cast_path_width (l : OddCharge.Label) (w : ℕ) (i j : Fin 4) :
    pathWidth l w i j = ((widen (nextTag l i) j*(widen l i*w)):ℕ) := by
  simp [pathWidth,widthAt]

private theorem marked_charge_at {l : OddCharge.Label} {w e : ℕ} {i j : Fin 4}
    (h : pathFlag l i j ≠ .ordinary) :
    (quarterPath l w e i j:ℝ)/4 =
      if pathWidth l (w:ℝ) i j < (if pathFlag l i j=.zero then (8:ℝ) else 16) then 1 else 0 := by
  unfold quarterPath quarterLeaf
  change nextTag (nextTag l i) j ≠ .ordinary at h
  unfold pathFlag
  rw [cast_path_width]
  generalize W : widen (nextTag l i) j*(widen l i*w)=b
  cases t : nextTag (nextTag l i) j
  · exact (h t).elim
  · simp [markZero]
    split <;> norm_num
  · simp [markOther]
    split <;> norm_num
  · simp [markOther]
    split <;> norm_num

omit [Field F] [CharZero F] in
private theorem atomic_small {Z : CommonPlaceList F P} {v : P} {z : F×F}
    {l : OddCharge.Label} {w e : ℕ} {i j : Fin 4}
    (odd : Z.p v ≠ 2) (pos : 0 < log (Z.p v:ℝ))
    (depth : Z.c z v=pathWidth l (w:ℝ) i j*log (Z.p v:ℝ))
    (dCap : Z.d z v ≤ Z.c z v)
    (marked : pathFlag l i j ≠ .ordinary →
      0 < pathWidth l (w:ℝ) i j ∧ Z.c z v-log (Z.p v:ℝ) ≤ Z.d z v)
    (orinary : pathFlag l i j = .ordinary →
      Z.c z v=0 ∧ (finalOrdinaryIndex l w e i=1 ∨ finalOrdinaryIndex l w e i=2 ∨ finalOrdinaryIndex l w e i=4) ∧
        (((finalOrdinaryIndex l w e i:ℕ):ℝ)⁻¹-1)*log (Z.p v:ℝ) ≤ Z.d z v) :
    (pathBonus l (w:ℝ) i j-(quarterPath l w e i j:ℝ)/4)*log (Z.p v:ℝ)
      ≤ oddNetAt Z v z := by
  by_cases f : pathFlag l i j = .ordinary
  · obtain ⟨dep,he,d⟩ := orinary f
    have H := ordinary_qtr (p:=Z.p v) rfl pos he d
    unfold pathBonus oddNetAt CommonPlaceList.payoff
    rw [f,flagBonus,zero_mul,zero_sub,ordinary_charge_at f,dep]
    simpa only [neg_div] using H
  · obtain ⟨wpos,dm⟩ := marked f
    have V := oddNetAt_flag (d:=Z.d z v) odd pos rfl (pathFlag l i j) f wpos
      (by simpa only [depth] using dCap) (by simpa only [depth] using dm)
    unfold pathBonus oddNetAt CommonPlaceList.payoff
    rw [marked_charge_at f]
    rw [depth]
    simpa only [sub_mul,mul_assoc,ite_mul,one_mul,zero_mul] using V

omit [Field F] [CharZero F] in
private theorem atomic_large {Z : CommonPlaceList F P} {v : P} {z : F×F}
    {l : OddCharge.Label} {w : ℝ} {i j : Fin 4}
    (odd : Z.p v ≠ 2) (pos : 0 < log (Z.p v:ℝ))
    (depth : Z.c z v=pathWidth l w i j*log (Z.p v:ℝ))
    (dCap : Z.d z v ≤ Z.c z v)
    (marked : pathFlag l i j ≠ .ordinary →
      0 < pathWidth l w i j ∧ Z.c z v-log (Z.p v:ℝ) ≤ Z.d z v)
    (ordinary : pathFlag l i j = .ordinary →
      Z.c z v=0 ∧ -(log (Z.p v:ℝ)) ≤ Z.d z v) :
    (pathBonus l w i j-1)*log (Z.p v:ℝ) ≤ oddNetAt Z v z := by
  by_cases f : pathFlag l i j = .ordinary
  · obtain ⟨dep,d⟩ := ordinary f
    have H := oddNetAt_ordinary (p:=Z.p v) pos.le pos.le d
    unfold pathBonus oddNetAt CommonPlaceList.payoff
    rw [f,flagBonus,zero_mul,zero_sub,dep,neg_one_mul]
    simpa only [zero_sub] using H
  · obtain ⟨wpos,dm⟩ := marked f
    have H := oddNetAt_flag (d:=Z.d z v) odd pos rfl (pathFlag l i j) f wpos
      (by simpa only [depth] using dCap) (by simpa only [depth] using dm)
    have L : (if pathWidth l w i j < (if pathFlag l i j=.zero then (8:ℝ) else 16)
        then log (Z.p v:ℝ) else 0) ≤ log (Z.p v:ℝ) := by
      by_cases h : pathWidth l w i j < (if pathFlag l i j=.zero then (8:ℝ) else 16)
      · rw [if_pos h]
      · rw [if_neg h]; exact pos.le
    unfold pathBonus oddNetAt CommonPlaceList.payoff
    rw [depth,sub_mul,one_mul,mul_assoc]
    exact (sub_le_sub_left L _).trans H

omit [CharZero F] in
/-- The actual raw logarithms and the declared projective mark-depth formula
imply the needed depth equality, with no bound or independent chart depth. -/
theorem common_markDepth_eq {Z : CommonPlaceList F P} {v : P} (V : RealOrder F)
    {z : F×F} (hn : z.2-z.1 ≠ 0) (hL : 0 ≤ log (Z.p v:ℝ))
    (raw : ∀ a : F, Z.rawLog v a = (-V.ν a)*log (Z.p v:ℝ))
    (chart : Z.c z v =
      max (Z.rawLog v z.1) (Z.rawLog v z.2) -
        min (min (Z.rawLog v z.1) (Z.rawLog v z.2)) (Z.rawLog v (z.2-z.1))) :
    Z.c z v = V.localWidth z * log (Z.p v:ℝ) := by
  let L : ℝ := log (Z.p v:ℝ)
  let a := V.ν z.1
  let b := V.ν z.2
  let c := V.ν (z.2-z.1)
  have hc : min a b ≤ c := by simpa only [a,b,c,min_comm] using V.sub_bound hn
  rw [chart,raw,raw,raw]
  change max (-a*L) (-b*L) - min (min (-a*L) (-b*L)) (-c*L) =
    (max (max a b) c - min (min a b) c)*L
  rw [← max_mul_of_nonneg _ _ hL,← min_mul_of_nonneg _ _ hL,
    ← min_mul_of_nonneg _ _ hL,max_neg_neg,min_neg_neg,min_neg_neg,min_eq_left hc]
  ring

private theorem leaf_gap_ne (D : Lifts F n x) (u : PivotChoice) (k : Fin 4)
    (m : Fin 4 → Fin 4) (i j : Fin 4)
    (nd : (fieldPair x D.z (liftIndex u)).1 ≠ (fieldPair x D.z (liftIndex u)).2) :
    (leafPair D u k m i j).2-(leafPair D u k m i j).1 ≠ 0 := by
  let p := liftIndex u
  let t := phaseS D.j (phaseS D.j (D.s p) k) i
  have tpow : t^4=(fieldPair x D.z p).2 := by
    unfold t
    rw [phase_pow D.j_sq,phase_pow D.j_sq,D.s_pow p]
  have first : (D.r p)^4≠t^4 := by rwa [D.r_pow p,tpow]
  have next : (D.r' p t)^4≠(phaseS D.j (phaseS D.j (D.s' p t) (m i)) j)^4 := by
    rw [phase_pow D.j_sq,phase_pow D.j_sq,D.r'_pow p t tpow,D.s'_pow p t tpow]
    exact (outputNZ first).2.2
  exact sub_ne_zero.mpr (outputNZ next).2.2.symm

/-- Converts the exact first-coefficient bounds on the actual Beal chart,
and the actual tame final index on ordinary leaves, into the previous odd
handoff RowBound without assuming any one-row or average payoff estimate. -/
theorem rowBound_from_beal_bounds (D : Lifts F n x) (Z : CommonPlaceList F P) (v : P)
    (V : RealOrder F) {b : ℕ} (T : OddPlaceTable n b (Z.p v))
    (hp : (Z.p v).Prime) (odd : Z.p v ≠ 2)
    (start : ∀ u : PivotChoice,
      let a := fieldPair x D.z (liftIndex u)
      a.1≠0 ∧ a.2≠0 ∧ a.1≠a.2)
    (tag_eq : ∀ u, T.tag u = V.localFlag (fieldPair x D.z (liftIndex u)))
    (width_eq : ∀ u, T.width u = V.localWidth (fieldPair x D.z (liftIndex u)))
    (cost_eq : ∀ u, T.cost u =
      if 2 ≤ OddSum.pivotVP n (Z.p v) then 64 else
      twoStep (T.tag u) (T.integralWidth u) (OddSum.pivotVP n (Z.p v)+1))
    (raw : ∀ a : F, Z.rawLog v a = (-V.ν a)*log (Z.p v:ℝ))
    (chart : ∀ z : F×F, Z.c z v =
      max (Z.rawLog v z.1) (Z.rawLog v z.2) -
        min (min (Z.rawLog v z.1) (Z.rawLog v z.2)) (Z.rawLog v (z.2-z.1)))
    (dCap : ∀ z : F×F, Z.d z v ≤ Z.c z v)
    (marked : ∀ u k m i j,
      let z := leafPair D u k m i j
      V.localFlag z ≠ .ordinary → Z.c z v-log (Z.p v:ℝ) ≤ Z.d z v)
    (ordinary : ∀ u k m,
      (∀ i j, V.labelDepth (leafPair D u k m i j) =
        (pathFlag (T.tag u) i j,pathWidth (T.tag u) (T.width u) i j)) →
      ∀ i j, pathFlag (T.tag u) i j=.ordinary →
        let z := leafPair D u k m i j
        if 2 ≤ OddSum.pivotVP n (Z.p v) then -log (Z.p v:ℝ) ≤ Z.d z v
        else
          let e := finalOrdinaryIndex (T.tag u) (T.integralWidth u) (OddSum.pivotVP n (Z.p v)+1) i
          (e=1 ∨ e=2 ∨ e=4) ∧ ((e:ℝ)⁻¹-1)*log (Z.p v:ℝ) ≤ Z.d z v) :
    RowBound D Z v T := by
  intro u
  let p := liftIndex u
  let l := T.tag u
  let w := T.width u
  let L : ℝ := log (Z.p v:ℝ)
  have pos : 0 < L := log_pos (by exact_mod_cast hp.one_lt)
  obtain ⟨a,bn,hnd⟩ := start u
  obtain ⟨k,m,hm⟩ := actual_leaf_chart D u V a bn hnd
  have profile (i j : Fin 4) :
      V.labelDepth (leafPair D u k m i j) = (pathFlag l i j,pathWidth l w i j) := by
    rw [hm i j,show V.labelDepth (fieldPair x D.z p) = (l,w) from
      Prod.ext (tag_eq u).symm (width_eq u).symm,successor_model_twice]
  have tag (i j : Fin 4) : V.localFlag (leafPair D u k m i j)=pathFlag l i j :=
    congrArg Prod.fst (profile i j)
  have width (i j : Fin 4) : V.localWidth (leafPair D u k m i j)=pathWidth l w i j :=
    congrArg Prod.snd (profile i j)
  have C (i j : Fin 4) : Z.c (leafPair D u k m i j) v=pathWidth l w i j*L := by
    rw [common_markDepth_eq V (leaf_gap_ne D u k m i j hnd) pos.le raw
      (chart (leafPair D u k m i j)),width i j]
  have M (i j : Fin 4) (hn : pathFlag l i j≠.ordinary) :
      0 < pathWidth l w i j ∧
        Z.c (leafPair D u k m i j) v-L ≤ Z.d (leafPair D u k m i j) v := by
    have H : V.localFlag (leafPair D u k m i j)≠.ordinary := by rwa [tag i j]
    have Lp := width_pos_of_flag V H
    exact ⟨(width i j) ▸ Lp,marked u k m i j H⟩
  have ord (i j : Fin 4) (h : pathFlag l i j=.ordinary) :
      Z.c (leafPair D u k m i j) v=0 := by
    have W := width_zero_of_ordinary V (leaf_gap_ne D u k m i j hnd) ((tag i j).trans h)
    rw [C i j,← width i j,W,zero_mul]
  change (0.042*(if l=.one then w else 0)-(T.cost u:ℝ)/64)*L ≤ oddRow D Z v u
  rw [oddRow,leafPair_mean D u (oddNetAt Z v) k m]
  by_cases large : 2 ≤ OddSum.pivotVP n (Z.p v)
  · rw [cost_eq u,if_pos large]
    rw [show ((64:ℕ):ℝ)/64=(1:ℝ) by norm_num]
    apply row_model_large pos.le
    intro i j
    apply atomic_large odd pos (C i j) (dCap _) (M i j)
    intro h
    exact ⟨ord i j h, by simpa only [if_pos large] using ordinary u k m profile i j h⟩
  · have hs : OddSum.pivotVP n (Z.p v) ≤ 1 := by omega
    let W := T.integralWidth u
    let e := OddSum.pivotVP n (Z.p v)+1
    have w_cast : (W:ℝ)=w := T.integralWidth_eq u hs
    rw [cost_eq u,if_neg large,← w_cast]
    apply row_model_integral pos.le
    intro i j
    apply atomic_small odd pos (by simpa only [w_cast] using C i j)
      (dCap _) (by simpa only [w_cast] using M i j)
    intro h
    obtain ⟨h0,h1⟩ := (show (finalOrdinaryIndex l W e i=1 ∨ finalOrdinaryIndex l W e i=2 ∨ finalOrdinaryIndex l W e i=4) ∧
      (((finalOrdinaryIndex l W e i:ℕ):ℝ)⁻¹-1)*L ≤ Z.d (leafPair D u k m i j) v from
      by simpa only [if_neg large] using ordinary u k m profile i j h)
    exact ⟨ord i j h,h0,h1⟩

end StrongRudin.FixedPivot.OddHandoff

namespace StrongRudin.FixedPivot.GlobalFinitePlaces
open Real
variable {F V : Type*} [Field F] [CharZero F] (P : GlobalFinitePlaces F V)

/-- The normalized real valuation attached to the existing global place.
The odd unit of 2 is proved from the original rational restriction. -/
noncomputable def oddRealOrder (v : V) (odd : P.prime v ≠ 2) : OddHandoff.RealOrder F where
  ν := fun a => -P.normalized v a/log (P.prime v:ℝ)
  mul := fun ha hb => by
    rw [P.normalized_mul v ha hb,neg_add,add_div]
  neg := fun a => by rw [P.normalized_neg]
  tri := fun {a b} h => by
    have le := P.normalized_triangle v h
    have hL : 0 < log (P.prime v:ℝ) := P.prime_log_pos v
    simp only [div_eq_mul_inv]
    rw [← min_mul_of_nonneg _ _ (inv_nonneg.mpr hL.le), min_neg_neg]
    exact mul_le_mul_of_nonneg_right (neg_le_neg le) (inv_nonneg.mpr hL.le)
  two := by
    have H := P.normalized_nat v 2 (by decide)
    have h : (2:ℕ).factorization (P.prime v) = 0 := by
      rw [(show Nat.Prime 2 by decide).factorization]
      simp [odd]
    simp [h] at H
    rw [H]
    simp

theorem oddRealOrder_raw (v : V) (odd : P.prime v ≠ 2) (a : F) :
    P.normalized v a = (-(P.oddRealOrder v odd).ν a)*log (P.prime v:ℝ) := by
  change _ = -(-P.normalized v a / log (P.prime v:ℝ))*log (P.prime v:ℝ)
  rw [← neg_div,neg_neg,div_mul_cancel₀ _ (P.prime_log_pos v).ne']

end StrongRudin.FixedPivot.GlobalFinitePlaces

namespace StrongRudin.FixedPivot.OddHandoff
open RealOrder StrongRudin.Archimedean
variable {F : Type*} [Field F] [CharZero F]

/-- Passing to the literal ratio does not adjoin either separate
homogeneous fourth-root scale. -/
theorem stepPair_ratio {r s : F} (hs : s≠0) (hn : r+s≠0) :
    (stepPair r s).1/(stepPair r s).2 =
      2*((r/s)^2+1)/(r/s+1)^2 := by
  have H : r/s+1=(r+s)/s := by field_simp [hs]
  rw [H]
  change 2*(r^2+s^2)/(r+s)^2=_
  field_simp [hs,hn]

omit [CharZero F] in
theorem ratio_fourth {r s a b : F} (ha : r^4=a) (hb : s^4=b) :
    (r/s)^4=a/b := by rw [div_pow,ha,hb]

/-- The selected integral coefficient argument is the actual local
flag chart, not a rescaled homogeneous coordinate. -/
def flagArgument (l : OddCharge.Label) (z : F×F) : F :=
  match l with
  | .pole => z.2/z.1
  | .one => 1-z.1/z.2
  | .ordinary | .zero => z.1/z.2

omit [CharZero F] in
private theorem vdiv (V : RealOrder F) {a b : F} (ha : a≠0) (hb : b≠0) :
    V.ν (a/b)=V.ν a-V.ν b := by
  have h := V.mul (a:=a/b) (b:=b) (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ _ hb] at h
  linarith only [h]

omit [CharZero F] in
theorem actual_flag_argument_order (V : RealOrder F) {z : F×F}
    (ha : z.1≠0) (hb : z.2≠0) (hc : z.2-z.1≠0) :
    V.ν (flagArgument (V.localFlag z) z)=V.localWidth z := by
  let a := V.ν z.1
  let b := V.ν z.2
  let c := V.ν (z.2-z.1)
  have vA := vdiv V ha hb
  have vB := vdiv V hb ha
  have vC : V.ν (1-z.1/z.2)=c-b := by
    rw [show 1-z.1/z.2=(z.2-z.1)/z.2 by field_simp [hb]]
    exact vdiv V hc hb
  change V.ν (flagArgument (tag3 a b c) z)=width3 a b c
  by_cases lt : b<a
  · have ne : V.ν z.2 ≠ V.ν z.1 := lt.ne
    have H := V.sub_eq_min hb ha ne
    change c=min b a at H
    rw [min_eq_left lt.le] at H
    rw [tag3,if_pos lt,flagArgument,vA,width3,max_eq_left lt.le,min_eq_right lt.le,H,
      max_eq_left lt.le,min_self]
  · have hba := le_of_not_gt lt
    by_cases ls : a<b
    · have ne : V.ν z.2 ≠ V.ν z.1 := ls.ne'
      have H := V.sub_eq_min hb ha ne
      change c=min b a at H
      rw [min_eq_right ls.le] at H
      rw [tag3,if_neg lt,if_pos ls,flagArgument,vB,width3,max_eq_right ls.le,min_eq_left ls.le,H,
        max_eq_left ls.le,min_self]
    · have lab : a=b := le_antisymm hba (le_of_not_gt ls)
      have H : a≤c := by
        have h := V.sub_bound hc
        change min b a ≤ c at h
        rwa [← lab,min_self] at h
      by_cases marked : a<c
      · rw [tag3,if_neg lt,if_neg ls,if_pos marked,flagArgument,vC,width3,← lab,
          max_self,min_self,max_eq_right H,min_eq_left H]
      · have ac : a=c := le_antisymm H (le_of_not_gt marked)
        rw [tag3,if_neg lt,if_neg ls,if_neg marked,flagArgument,vA,width3,← lab,← ac,
          max_self,max_self,min_self,min_self]
        change a-b=a-a
        rw [← lab]

/-- Finite real input obtained from an extended first-coefficient
valuation. None represents +infinity, not zero logarithm. -/
noncomputable def capCoefficient (c : ℝ) : Option ℝ → ℝ
  | none => c
  | some d => min c d

theorem capCoefficient_upper (c : ℝ) (o : Option ℝ) :
    capCoefficient c o ≤ c := by cases o <;> simp [capCoefficient]

theorem capCoefficient_lower {c d : ℝ} (hd : d≤c)
    (o : Option ℝ) (h : ∀ a, o=some a → d≤a) : d≤capCoefficient c o := by
  cases o with
  | none => exact hd
  | some a => exact le_min hd (h a rfl)

/-- The marked specialization d ≥ c−log(p), with the exact same c. -/
theorem capCoefficient_marked {c L : ℝ} (hL : 0 ≤ L)
    (o : Option ℝ) (h : ∀ a, o=some a → c-L≤a) : c-L≤capCoefficient c o :=
  capCoefficient_lower (sub_le_self c hL) o h

/-- At an ordinary flag c=0, any nonpositive tame derivative lower
bound survives the cap, including −log(p) for the large branch. -/
theorem capCoefficient_unmarked {d : ℝ} (hd : d≤0)
    (o : Option ℝ) (h : ∀ a, o=some a → d≤a) : d≤capCoefficient 0 o :=
  capCoefficient_lower hd o h

end StrongRudin.FixedPivot.OddHandoff
namespace StrongRudin.FixedPivot.OddHandoff
open StrongRudin.Archimedean RealOrder Real Finset
noncomputable section
variable {F : Type*} [Field F] [CharZero F] {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

/-- The chosen square root is coherent whenever both physical labels
are the same. No condition on the two layers of fourth-root choices. -/
def CoherentSquare (D : Lifts F n x) : Prop :=
  ∀ (σ τ : StrongRudin.Archimedean.Label) (i j : Fin 4),
    σ 4=τ 4 → σ (labelSlot i)=τ (labelSlot j) → D.z σ i = D.z τ j

theorem canonicalSquare (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) :
    CoherentSquare (CanonicalRadicalField.lifts n x) := by
  intro σ τ i j hA hB
  apply Subtype.ext
  change (CanonicalRadicalField.choices n x).z σ i=(CanonicalRadicalField.choices n x).z τ j
  simp [CanonicalRadicalField.choices,FiniteRadicalChoices.ofRootChoice,hA,hB]

private theorem labelSlot_inj : Function.Injective labelSlot :=
  fun _i _j h => Fin.ext (congrArg (fun k : Fin 5 => k.val) h)

private theorem labelSlot_not_pivot (i : Fin 4) : labelSlot i ≠ 4 := by
  intro f
  have E := congrArg Fin.val f
  change i.val=4 at E
  omega

private theorem slot_swap (i j k : Fin 4) :
    Equiv.swap (labelSlot i) (labelSlot j) (labelSlot k) =
      labelSlot (Equiv.swap i j k) := by
  by_cases ki : k=i
  · subst k; rw [Equiv.swap_apply_left,Equiv.swap_apply_left]
  · by_cases kj : k=j
    · subst k; rw [Equiv.swap_apply_right,Equiv.swap_apply_right]
    · rw [Equiv.swap_apply_of_ne_of_ne ki kj,
        Equiv.swap_apply_of_ne_of_ne (fun h => ki (labelSlot_inj h)) (fun h => kj (labelSlot_inj h))]

private def swapAction (i j : Fin 4) (u : PivotChoice) : PivotChoice :=
  (⟨(Equiv.swap (labelSlot i) (labelSlot j)).trans u.1.val,
      by rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (Ne.symm (labelSlot_not_pivot i))
        (Ne.symm (labelSlot_not_pivot j)),u.1.property]⟩,
    fun k => u.2 (Equiv.swap i j k))

private theorem swapAction_involution (i j : Fin 4) :
    Function.Involutive (swapAction i j) := by
  intro u
  apply Prod.ext
  · apply Subtype.ext
    apply Equiv.ext
    intro k
    change u.1.val (Equiv.swap (labelSlot i) (labelSlot j)
      (Equiv.swap (labelSlot i) (labelSlot j) k))=_
    rw [Equiv.swap_apply_self]
  · funext k
    change u.2 (Equiv.swap i j (Equiv.swap i j k))=_
    rw [Equiv.swap_apply_self]

def swapChoice (i j : Fin 4) : PivotChoice ≃ PivotChoice :=
  (swapAction_involution i j).toPerm _

private def mi (D : Lifts F n x) (u : PivotChoice) (i j : Fin 4) : F :=
  actualMinor x u.1.val (D.z u.1.val) u.2 i j

omit [CharZero F] in
private theorem mi_swap (D : Lifts F n x) (coh : CoherentSquare D)
    (i j : Fin 4) (u : PivotChoice) (a b : Fin 4) :
    mi D (swapChoice i j u) a b = mi D u (Equiv.swap i j a) (Equiv.swap i j b) := by
  let σ := u.1.val
  let τ := (swapChoice i j u).1.val
  have h (k : Fin 4) : τ (labelSlot k)=σ (labelSlot (Equiv.swap i j k)) := by
    change σ (Equiv.swap (labelSlot i) (labelSlot j) (labelSlot k))=_
    rw [slot_swap]
  have h4 : τ 4=σ 4 := (swapChoice i j u).1.property.trans u.1.property.symm
  have z (k : Fin 4) : D.z τ k=D.z σ (Equiv.swap i j k) := coh _ _ _ _ h4 (h k)
  unfold mi actualMinor
  change (if u.2 (Equiv.swap i j a) then (x (τ (labelSlot a)):F) else -(x (τ (labelSlot a)):F))*D.z τ b -
    (if u.2 (Equiv.swap i j b) then (x (τ (labelSlot b)):F) else -(x (τ (labelSlot b)):F))*D.z τ a = _
  rw [h a,h b,z a,z b]
  rfl

omit [CharZero F] in
private theorem mi_antisymm (D : Lifts F n x) (u : PivotChoice) (i j : Fin 4) :
    mi D u j i = -mi D u i j := by unfold mi actualMinor; ring

omit [CharZero F] in
private theorem triple_field (D : Lifts F n x) (u : PivotChoice) :
    let a := fieldPair x D.z (liftIndex u)
    a = (mi D u 0 1*mi D u 2 3,mi D u 0 2*mi D u 1 3) ∧
    a.2-a.1 = mi D u 0 3*mi D u 1 2 :=
  ⟨rfl,pair_third_field x D.z _ _⟩

omit [CharZero F] in
private theorem swap13_products (D : Lifts F n x) (coh : CoherentSquare D) (u : PivotChoice) :
    let a := fieldPair x D.z (liftIndex u)
    let b := fieldPair x D.z (liftIndex (swapChoice 1 3 u))
    b.1= -(a.2-a.1) ∧ b.2= -a.2 ∧ b.2-b.1= -a.1 := by
  obtain ⟨a,c⟩ := triple_field D u
  obtain ⟨b,_⟩ := triple_field D (swapChoice 1 3 u)
  dsimp only at a b c ⊢
  rw [c,b,a]
  simp only [mi_swap D coh,Equiv.swap_apply_left,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 4)≠1) (by decide : (0:Fin 4)≠3),
    Equiv.swap_apply_of_ne_of_ne (by decide : (2:Fin 4)≠1) (by decide : (2:Fin 4)≠3)]
  simp only [mi_antisymm D u 1 2,mi_antisymm D u 1 3]
  have P := c
  rw [a] at P
  dsimp only at P ⊢
  refine ⟨by ring,by ring,?_⟩
  linear_combination -P

omit [CharZero F] in
private theorem swap23_products (D : Lifts F n x) (coh : CoherentSquare D) (u : PivotChoice) :
    let a := fieldPair x D.z (liftIndex u)
    let b := fieldPair x D.z (liftIndex (swapChoice 2 3 u))
    b.1= -a.1 ∧ b.2= a.2-a.1 ∧ b.2-b.1= a.2 := by
  obtain ⟨a,c⟩ := triple_field D u
  obtain ⟨b,_⟩ := triple_field D (swapChoice 2 3 u)
  dsimp only at a b c ⊢
  rw [c,b,a]
  simp only [mi_swap D coh,Equiv.swap_apply_left,Equiv.swap_apply_right,
    Equiv.swap_apply_of_ne_of_ne (by decide : (0:Fin 4)≠2) (by decide : (0:Fin 4)≠3),
    Equiv.swap_apply_of_ne_of_ne (by decide : (1:Fin 4)≠2) (by decide : (1:Fin 4)≠3)]
  simp only [mi_antisymm D u 2 3]
  have P := c
  rw [a] at P
  dsimp only at P ⊢
  refine ⟨by ring,trivial,?_⟩
  linear_combination -P

end
end StrongRudin.FixedPivot.OddHandoff

namespace StrongRudin.FixedPivot.OddHandoff
open StrongRudin.Archimedean RealOrder Real Finset
noncomputable section
variable {F : Type*} [Field F] [CharZero F] {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

private theorem oneIff (a b c : ℝ) (ab : min b c ≤ a) (ba : min a c ≤ b) :
    (tag3 a b c=.one ↔ b<c) ∧ (tag3 a b c=.one ↔ a<c) := by
  have locked (h : b<c) : a=b := by
    have qa : b≤a := by rwa [min_eq_left h.le] at ab
    have q : a≤b := by
      by_contra ht
      exact ((not_lt_of_ge ba) (lt_min (lt_of_not_ge ht) h)).elim
    exact le_antisymm q qa
  have locked' (h : a<c) : a=b := by
    have qb : a≤b := by rwa [min_eq_left h.le] at ba
    have q : b≤a := by
      by_contra ht
      exact ((not_lt_of_ge ab) (lt_min (lt_of_not_ge ht) h)).elim
    exact le_antisymm qb q
  have forward : tag3 a b c=.one → a=b ∧ a<c := by
    unfold tag3
    by_cases h : b<a
    · simp [h]
    · by_cases i : a<b
      · simp [h,i]
      · by_cases k : a<c
        · intro _
          exact ⟨le_antisymm (le_of_not_gt h) (le_of_not_gt i),k⟩
        · simp [h,i,k]
  refine ⟨⟨fun h => (forward h).1 ▸ (forward h).2,?_⟩,
    ⟨fun h => (forward h).2,?_⟩⟩
  · intro h
    simp [tag3,locked h,h]
  · intro h
    have H := locked' h
    simp [tag3,← H,h]

omit [CharZero F] in
private theorem triple_lower (V : RealOrder F) {z : F×F}
    (aNZ : z.1 ≠ 0) (bNZ : z.2 ≠ 0) :
    min (V.ν z.2) (V.ν (z.2-z.1)) ≤ V.ν z.1 ∧
    min (V.ν z.1) (V.ν (z.2-z.1)) ≤ V.ν z.2 := by
  have ja : z.2-(z.2-z.1)=z.1 := by ring
  have jb : z.1+(z.2-z.1)=z.2 := by ring
  have A := V.sub_bound (r:=z.2) (s:=z.2-z.1) (by rwa [ja])
  have B := V.tri (a:=z.1) (b:=z.2-z.1) (by rwa [jb])
  rw [ja] at A
  rw [jb] at B
  exact ⟨A,B⟩

private theorem tagZeroIff (a b c : ℝ) : tag3 a b c=.zero ↔ b<a := by
  unfold tag3
  split_ifs <;> simp_all

private theorem tagPoleIff (a b c : ℝ) : tag3 a b c=.pole ↔ a<b := by
  unfold tag3
  split_ifs with h b c <;> simp_all [not_lt_of_ge,le_of_lt]

/-- At each actual rational place, the two reorderings act on the same
sampled physical four sites and their same individual signs. -/
def actualMarkTransport (D : Lifts F n x) (coh : CoherentSquare D) (V : RealOrder F)
    (start : ∀ u : PivotChoice,
      let a := fieldPair x D.z (liftIndex u)
      a.1≠0 ∧ a.2≠0 ∧ a.1≠a.2) :
    MarkTransport (fun u => V.localWidth (fieldPair x D.z (liftIndex u)))
      (fun u => V.localFlag (fieldPair x D.z (liftIndex u))) := by
  refine ⟨swapChoice 1 3,swapChoice 2 3,?_,?_,?_,?_,?_⟩
  · intro u
    obtain ⟨a,b,_⟩ := start u
    have H := triple_lower V a b
    obtain ⟨A,B,C⟩ := swap13_products D coh u
    unfold localFlag values
    rw [C,A,B,V.neg,V.neg,V.neg,tagZeroIff]
    exact (oneIff _ _ _ H.1 H.2).1
  · intro u
    obtain ⟨a,b,_⟩ := start u
    have H := triple_lower V a b
    obtain ⟨A,B,C⟩ := swap23_products D coh u
    unfold localFlag values
    rw [C,A,B,V.neg,tagPoleIff]
    exact (oneIff _ _ _ H.1 H.2).2
  · intro u
    obtain ⟨A,B,C⟩ := swap13_products D coh u
    unfold localWidth values width3
    rw [C,A,B,V.neg,V.neg,V.neg]
    dsimp only
    ac_rfl
  · intro u
    obtain ⟨A,B,C⟩ := swap23_products D coh u
    unfold localWidth values width3
    rw [C,A,B,V.neg]
    dsimp only
    ac_rfl
  · intro u h
    exact width_zero_of_ordinary V (sub_ne_zero.mpr (start u).2.2.symm) h

end
end StrongRudin.FixedPivot.OddHandoff

namespace StrongRudin.FixedPivot.OddHandoff
open Real Finset StrongRudin.Archimedean
noncomputable section
variable {F V : Type*} [Field F] [CharZero F] {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

/-- The arithmetic support is kept as part of the one exceptional set.
None of the added fibers can be dropped midway in the construction. -/
def oddWindowExceptional (e : Set ℕ) (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) : Set ℕ :=
  e ∪ (↑(OddSum.arithmeticSupport (x 4).toNat n) : Set ℕ)

theorem oddWindowExceptional_finite (e : Set ℕ) (he : e.Finite) :
    (oddWindowExceptional e n x).Finite :=
  he.union (OddSum.arithmeticSupport (x 4).toNat n).finite_toSet

theorem actualWindow_oddPrimeImage {Q : GlobalFinitePlaces F V} (D : Lifts F n x)
    (e : Set ℕ) (der : F×F → V → ℝ)
    [Fintype (Q.retainedPlaces (finalPlaceCoordinate D) e)] {p : ℕ} :
    p ∈ oddPrimeImage (Q.actualPlaceList D e der) ↔
      p.Prime ∧ p≠2 ∧ p ∈ Q.markedPrimes (finalPlaceCoordinate D) e := by
  let Z := Q.actualPlaceList D e der
  constructor
  · intro h
    obtain ⟨ne,im⟩ := Finset.mem_erase.mp h
    obtain ⟨v,_,eq⟩ := Finset.mem_image.mp im
    change Q.prime v.val=p at eq
    exact ⟨eq ▸ Q.isPrime v.val,ne,eq ▸ v.property⟩
  · rintro ⟨pp,ne,h⟩
    refine Finset.mem_erase.mpr ⟨ne,?_⟩
    by_contra no
    have H (v : Q.retainedPlaces (finalPlaceCoordinate D) e) :
        Q.prime v.val ≠ p := by
      intro q
      exact no (Finset.mem_image.mpr ⟨v,Finset.mem_univ _,q⟩)
    have E : (univ.filter (fun v : Q.retainedPlaces (finalPlaceCoordinate D) e =>
        Q.prime v.val=p)) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      exact fun v m => H v ((Finset.mem_filter.mp m).2)
    have A := Q.retainedFiber_weight (finalPlaceCoordinate D) e p pp h
    rw [E,Finset.sum_empty] at A
    norm_num at A

theorem actualWindow_oddFiber {Q : GlobalFinitePlaces F V} (D : Lifts F n x)
    (e : Set ℕ) (der : F×F → V → ℝ)
    [Fintype (Q.retainedPlaces (finalPlaceCoordinate D) e)] {p : ℕ}
    (mem : p ∈ oddPrimeImage (Q.actualPlaceList D e der)) :
    (∑ v : Q.retainedPlaces (finalPlaceCoordinate D) e with
      (Q.actualPlaceList D e der).p v=p, (Q.actualPlaceList D e der).mass v)=1 := by
  obtain ⟨pr,_,mark⟩ := (actualWindow_oddPrimeImage D e der).1 mem
  exact Q.retainedFiber_weight (finalPlaceCoordinate D) e p pr mark

theorem actualWindow_arithmeticSupport {Q : GlobalFinitePlaces F V} (D : Lifts F n x)
    (e : Set ℕ) (der : F×F → V → ℝ)
    [Fintype (Q.retainedPlaces (finalPlaceCoordinate D) e)]
    (keep : (↑(OddSum.arithmeticSupport (x 4).toNat n) : Set ℕ) ⊆ e) :
    OddSum.arithmeticSupport (x 4).toNat n ⊆ oddPrimeImage (Q.actualPlaceList D e der) := by
  intro p h
  obtain ⟨pp,ne⟩ := OddSum.arithmeticSupport_places (x 4).toNat n p h
  exact (actualWindow_oddPrimeImage D e der).2 ⟨pp,ne,Or.inl (Or.inr (keep h))⟩

end
end StrongRudin.FixedPivot.OddHandoff

namespace StrongRudin.FixedPivot.OddHandoff
open Real Finset StrongRudin.Archimedean StrongRudin RealOrder
noncomputable section
variable {F : Type*} [Field F] [CharZero F] {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

/-- Initial actual minors are nonzero and the pair is not on the
third marked chart, before any p-adic data are used. -/
theorem actualStart {q a : ℤ} (hn : StrictMono n) (hx : ∀ i, 0 < x i)
    (hit : ∀ i, (x i)^2=a+q*(n i:ℤ)) (D : Lifts F n x) :
    ∀ u : PivotChoice,
      let a := fieldPair x D.z (liftIndex u)
      a.1≠0 ∧ a.2≠0 ∧ a.1≠a.2 := by
  intro u
  obtain ⟨eq,_⟩ := triple_field D u
  have H (i j : Fin 4) (ne : i≠j) : mi D u i j≠0 :=
    (actual_minor_nonzero hn hx hit u.1.val (D.z u.1.val) (D.z_sq u.1.val)
      u.2 ne).1
  refine ⟨?_,?_,actual_pair_field_distinct hn hx hit D _⟩
  · rw [eq]
    exact mul_ne_zero (H 0 1 (by decide)) (H 2 3 (by decide))
  · rw [eq]
    exact mul_ne_zero (H 0 2 (by decide)) (H 1 3 (by decide))

def initialPairAt (D : Lifts F n x) (u : PivotChoice) : F×F :=
  fieldPair x D.z (liftIndex u)

def actualWidth (D : Lifts F n x) (V : RealOrder F) (u : PivotChoice) : ℝ :=
  V.localWidth (initialPairAt D u)

def actualTag (D : Lifts F n x) (V : RealOrder F) (u : PivotChoice) : OddCharge.Label :=
  V.localFlag (initialPairAt D u)

/-- Exactly the independent actual signed-minor data. That lane owns
these valuation statements at the one normalized place. No cost, flag,
transport, width positivity, analytic row, mean or prime masses here. -/
structure SignedMinorInput (D : Lifts F n x) (V : RealOrder F) (p : ℕ) where
  residue : Pivot → (Signs ≃ OriginalSigns)
  width_orders : ∀ σ s, OddSum.pivotVP n p < 2*(x 4).toNat.factorization p →
    actualWidth D V (σ,s) = modelWidth n (x 4).toNat p σ ((residue σ s).2)
  integralWidth : PivotChoice → ℕ
  integralWidth_eq : ∀ u, OddSum.pivotVP n p ≤ 1 → (integralWidth u:ℝ) = actualWidth D V u
  endpoint : Pivot → Fin 6 → Fin 4
  remainders : Pivot → Fin 6 → Signs → ℕ
  pair_flip : ∀ σ i s, OddSum.pivotVP n p ≤ 1 →
    remainders σ i s + remainders σ i (OddCharge.flip (endpoint σ i) s) =
      actualCollision n p i
  clean_unramified : ∀ σ s, OddSum.pivotVP n p=0 → (∑ i,remainders σ i s)=0 →
    ∃ (r : OddCharge.SignFrame) (v : Fin 4 → Fin 4 → ℕ),
      (∀ i j, v i j=(2*(x 4).toNat.factorization p)*OddCharge.equalEdge r i j) ∧
      integralWidth (σ,s) = OddCharge.range3 (v 0 1+v 2 3) (v 0 2+v 1 3) (v 0 3+v 1 2)
  clean_one_ramified : ∀ σ s, OddSum.pivotVP n p=1 → (∑ i,remainders σ i s)=0 →
    integralWidth (σ,s)=0

def canonicalOddCost {D : Lifts F n x} {V : RealOrder F} {p : ℕ}
    (M : SignedMinorInput D V p) (u : PivotChoice) : ℕ :=
  if 2 ≤ OddSum.pivotVP n p then 64 else
  OddCharge.twoStep (actualTag D V u) (M.integralWidth u) (OddSum.pivotVP n p+1)

omit [CharZero F] in
private theorem localWidth_nonneg' (V : RealOrder F) (z : F×F) : 0 ≤ V.localWidth z := by
  unfold localWidth width3
  exact sub_nonneg.mpr (((min_le_left _ _).trans (min_le_left _ _)).trans
    ((le_max_left _ _).trans (le_max_left _ _)))

def actualOddTable {D : Lifts F n x} {V : RealOrder F} {p : ℕ}
    (coh : CoherentSquare D)
    (start : ∀ u : PivotChoice, let a := initialPairAt D u; a.1≠0 ∧ a.2≠0 ∧ a.1≠a.2)
    (M : SignedMinorInput D V p) : OddPlaceTable n (x 4).toNat p where
  width := actualWidth D V
  tag := actualTag D V
  cost := canonicalOddCost M
  residue := M.residue
  width_nonneg := fun u => localWidth_nonneg' V (initialPairAt D u)
  width_orders := M.width_orders
  mark_transport := actualMarkTransport D coh V start
  integralWidth := M.integralWidth
  integralWidth_eq := M.integralWidth_eq
  cost_table := by
    intro u h
    unfold canonicalOddCost
    rw [if_neg (by omega)]
  zero_ordinary := by
    intro u h wit
    by_contra ht
    have H := width_pos_of_flag V ht
    have A := M.integralWidth_eq u h
    rw [wit,Nat.cast_zero] at A
    exact H.ne' A.symm
  large_cost := by
    intro u h
    unfold canonicalOddCost
    rw [if_pos h]
  endpoint := M.endpoint
  remainders := M.remainders
  pair_flip := M.pair_flip
  clean_unramified := M.clean_unramified
  clean_one_ramified := M.clean_one_ramified

end
end StrongRudin.FixedPivot.OddHandoff

namespace StrongRudin.FixedPivot.OddHandoff
open Real Finset StrongRudin.Archimedean StrongRudin RealOrder
noncomputable section
variable {F V : Type*} [Field F] [CharZero F] {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

/-- The parameter passed to the first-coefficient functional, at the same
specified odd place as the row valuations. -/
def oddChartArgument (Q : GlobalFinitePlaces F V) (v : V) (odd : Q.prime v≠2) (z : F×F) : F :=
  flagArgument ((Q.oddRealOrder v odd).localFlag z) z

/-- None is +infinity (first coefficient zero). The finite derivative
representative for CommonPlaceList is then chosen to equal c. -/
def commonChartDerivative (Q : GlobalFinitePlaces F V) (K : F → V → Option ℝ)
    (dyadic : F×F → V → ℝ) (z : F×F) (v : V) : ℝ :=
  if odd : Q.prime v≠2 then
    (K (oddChartArgument Q v odd z) v).getD (Q.markDepth v z.1 z.2)
  else dyadic z v

theorem actualPlaceList_chartD (Q : GlobalFinitePlaces F V) (D : Lifts F n x)
    (ex : Set ℕ) (K : F → V → Option ℝ) (dyadic : F×F → V → ℝ)
    (v : Q.retainedPlaces (finalPlaceCoordinate D) ex) (odd : Q.prime v.val≠2) (z : F×F) :
    let Z := Q.actualPlaceList D ex (commonChartDerivative Q K dyadic)
    Z.d z v = capCoefficient (Z.c z v) (K (oddChartArgument Q v.val odd z) v.val) := by
  change min (Q.markDepth v.val z.1 z.2) (commonChartDerivative Q K dyadic z v.val) =
    capCoefficient (Q.markDepth v.val z.1 z.2) (K (oddChartArgument Q v.val odd z) v.val)
  unfold commonChartDerivative
  rw [dif_pos odd]
  cases K (oddChartArgument Q v.val odd z) v.val <;> simp [capCoefficient]

/-- Mathematically, Tame v s e means s belongs to a finite tame extension
of Q_p inside the chosen completed place, with absolute ramification e.
C is the actual first coefficient in log(p) units; none = +infinity.
This is the exact numerical specialization of Beal Lemma 4.1 on an
integral flag coordinate, not a payoff and not an imported axiom. -/
def BealFirstCoeff (Q : GlobalFinitePlaces F V) (C : F → V → Option ℝ)
    (Tame : V → F → ℕ → Prop) : Prop :=
  ∀ (v : V) (odd : Q.prime v≠2) (s : F) (e : ℕ),
    s≠0 → 0≤(Q.oddRealOrder v odd).ν s → 0<e → Tame v s e →
      ∀ value : ℝ, C s v=some value →
        ((Q.oddRealOrder v odd).ν s-1)*log (Q.prime v:ℝ) ≤ value ∧
        ((e:ℝ)⁻¹-1)*log (Q.prime v:ℝ) ≤ value

/-- The outstanding number-field input concerns actual ratio towers,
for each actual branch. The model exponent is required only on the
ordinary leaves charged using the small-r table. This contains no
coefficient or spectral-payoff assumption. -/
def TameRatioWitness (Q : GlobalFinitePlaces F V) (D : Lifts F n x)
    (v : V) (odd : Q.prime v≠2)
    (M : SignedMinorInput D (Q.oddRealOrder v odd) (Q.prime v))
    (Tame : V → F → ℕ → Prop) : Prop :=

  ∀ (u : PivotChoice) (k : Fin 4) (m : Fin 4 → Fin 4) i j,
    ∃ e : ℕ, 0<e ∧ Tame v (oddChartArgument Q v odd (leafPair D u k m i j)) e ∧
      ((∀ i j,
        (Q.oddRealOrder v odd).labelDepth (leafPair D u k m i j) =
          (pathFlag (actualTag D (Q.oddRealOrder v odd) u) i j,
            pathWidth (actualTag D (Q.oddRealOrder v odd) u)
              (actualWidth D (Q.oddRealOrder v odd) u) i j)) →
      OddSum.pivotVP n (Q.prime v) ≤ 1 →
      (Q.oddRealOrder v odd).localFlag (leafPair D u k m i j)=.ordinary →
      e = finalOrdinaryIndex (actualTag D (Q.oddRealOrder v odd) u)
        (M.integralWidth u) (OddSum.pivotVP n (Q.prime v)+1) i ∧
        (e=1 ∨ e=2 ∨ e=4))

omit [CharZero F] in
private theorem argument_ne {z : F×F} (a : z.1≠0) (b : z.2≠0) (c : z.2-z.1≠0)
    (l : OddCharge.Label) : flagArgument l z≠0 := by
  cases l
  · exact div_ne_zero a b
  · exact div_ne_zero a b
  · change 1-z.1/z.2≠0
    rw [show 1-z.1/z.2=(z.2-z.1)/z.2 by field_simp [b]]
    exact div_ne_zero c b
  · exact div_ne_zero b a

private theorem leafPair_NZ (D : Lifts F n x) (u : PivotChoice) (k : Fin 4)
    (m : Fin 4 → Fin 4) (i j : Fin 4)
    (nd : (initialPairAt D u).1≠(initialPairAt D u).2) :
    (leafPair D u k m i j).1≠0 ∧ (leafPair D u k m i j).2≠0 ∧
      (leafPair D u k m i j).2-(leafPair D u k m i j).1≠0 := by
  let p := liftIndex u
  let t := phaseS D.j (phaseS D.j (D.s p) k) i
  have tpow : t^4=(fieldPair x D.z p).2 := by
    unfold t
    rw [phase_pow D.j_sq,phase_pow D.j_sq,D.s_pow p]
  have first : (D.r p)^4≠t^4 := by rw [D.r_pow p,tpow]; exact nd
  have next : (D.r' p t)^4≠(phaseS D.j (phaseS D.j (D.s' p t) (m i)) j)^4 := by
    rw [phase_pow D.j_sq,phase_pow D.j_sq,D.r'_pow p t tpow,D.s'_pow p t tpow]
    exact (outputNZ first).2.2
  obtain ⟨a,b,c⟩ := outputNZ next
  exact ⟨a,b,sub_ne_zero.mpr c.symm⟩

end
end StrongRudin.FixedPivot.OddHandoff

namespace StrongRudin.FixedPivot.OddHandoff
open Real Finset StrongRudin.Archimedean StrongRudin RealOrder
noncomputable section
variable {F V : Type*} [Field F] [CharZero F] {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

private theorem leafCap_from_Beal (Q : GlobalFinitePlaces F V) (D : Lifts F n x)
    (ex : Set ℕ) (C : F → V → Option ℝ) (dyadic : F×F → V → ℝ)
    (Tame : V → F → ℕ → Prop) (beal : BealFirstCoeff Q C Tame)
    (v : Q.retainedPlaces (finalPlaceCoordinate D) ex) (odd : Q.prime v.val≠2)
    {z : F×F} (nz : z.1≠0 ∧ z.2≠0 ∧ z.2-z.1≠0)
    {e : ℕ} (he : 0<e) (ht : Tame v.val (oddChartArgument Q v.val odd z) e) :
    let Z := Q.actualPlaceList D ex (commonChartDerivative Q C dyadic)
    Z.c z v-log (Z.p v:ℝ) ≤ Z.d z v ∧
      ((e:ℝ)⁻¹-1)*log (Z.p v:ℝ) ≤ Z.d z v := by
  let W := Q.oddRealOrder v.val odd
  let A := oddChartArgument Q v.val odd z
  let Z := Q.actualPlaceList D ex (commonChartDerivative Q C dyadic)
  let L : ℝ := log (Z.p v:ℝ)
  have Lp : 0 < L := Q.prime_log_pos v.val
  have act : W.ν A=W.localWidth z :=
    actual_flag_argument_order W nz.1 nz.2.1 nz.2.2
  have note : A≠0 := argument_ne nz.1 nz.2.1 nz.2.2 _
  have subc : 0 ≤ W.ν A := by rw [act]; exact localWidth_nonneg' W z
  have c : Z.c z v=W.ν A * L := by
    rw [act]
    exact common_markDepth_eq W nz.2.2 Lp.le (Q.oddRealOrder_raw v.val odd) rfl
  change Z.c z v-L ≤ Z.d z v ∧ ((e:ℝ)⁻¹-1)*L ≤ Z.d z v
  rw [actualPlaceList_chartD Q D ex C dyadic v odd z]
  have hCoeff (b : ℝ) (h : C A v.val=some b) :
      Z.c z v-L≤b ∧ ((e:ℝ)⁻¹-1)*L≤b := by
    have H := beal v.val odd A e note subc he ht b h
    rw [c]
    constructor
    · have h' : (W.ν A-1)*L ≤ b := H.1
      simpa only [sub_mul,one_mul] using h'
    · exact H.2
  refine ⟨capCoefficient_marked Lp.le _ (fun b h => (hCoeff b h).1),?_⟩
  apply capCoefficient_lower _ _ (fun b h => (hCoeff b h).2)
  have ee : (1:ℝ) ≤ e := by exact_mod_cast he
  have ine : (e:ℝ)⁻¹ ≤ 1 := (inv_le_one₀ (lt_of_lt_of_le zero_lt_one ee)).2 ee
  have n : ((e:ℝ)⁻¹-1)*L ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ine) Lp.le
  exact n.trans (Q.markDepth_nonneg v.val z.1 z.2)

theorem rowBound_actual_places (Q : GlobalFinitePlaces F V) (D : Lifts F n x)
    (coh : CoherentSquare D)
    (start : ∀ u : PivotChoice, let a := initialPairAt D u; a.1≠0 ∧ a.2≠0 ∧ a.1≠a.2)
    (ex : Set ℕ) (C : F → V → Option ℝ) (dyadic : F×F → V → ℝ)
    (Tame : V → F → ℕ → Prop) (beal : BealFirstCoeff Q C Tame)
    (v : Q.retainedPlaces (finalPlaceCoordinate D) ex) (odd : Q.prime v.val≠2)
    (M : SignedMinorInput D (Q.oddRealOrder v.val odd) (Q.prime v.val))
    (ram : TameRatioWitness Q D v.val odd M Tame) :
    RowBound D (Q.actualPlaceList D ex (commonChartDerivative Q C dyadic)) v
      (actualOddTable coh start M) := by
  let Z := Q.actualPlaceList D ex (commonChartDerivative Q C dyadic)
  let W := Q.oddRealOrder v.val odd
  let T := actualOddTable coh start M
  refine rowBound_from_beal_bounds D Z v W T (Q.isPrime v.val) odd start
    (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (Q.oddRealOrder_raw v.val odd)
    (fun _ => rfl) (fun _ => min_le_left _ _) ?_ ?_
  · intro u k m i j z _
    obtain ⟨e,he,hT,_⟩ := ram u k m i j
    exact (leafCap_from_Beal Q D ex C dyadic Tame beal v odd
      (leafPair_NZ D u k m i j (start u).2.2) he hT).1
  · intro u k m pp i j ord
    obtain ⟨e,he,hT,hOrd⟩ := ram u k m i j
    have smallStage := leafCap_from_Beal Q D ex C dyadic Tame beal v odd
      (leafPair_NZ D u k m i j (start u).2.2) he hT
    dsimp only at smallStage ⊢
    change (if 2 ≤ OddSum.pivotVP n (Q.prime v.val) then
      -log (Q.prime v.val:ℝ) ≤ Z.d (leafPair D u k m i j) v else _) 
    split_ifs with large
    · have zero : 0 ≤ Z.c (leafPair D u k m i j) v := Q.markDepth_nonneg v.val _ _
      have lo : -log (Q.prime v.val:ℝ) ≤ Z.c (leafPair D u k m i j) v-log (Q.prime v.val:ℝ) := by
        linarith only [zero]
      exact lo.trans smallStage.1
    · have hSmall : OddSum.pivotVP n (Q.prime v.val)≤1 := by omega
      have hF : W.localFlag (leafPair D u k m i j)=.ordinary := by
        exact (congrArg Prod.fst (pp i j)).trans ord
      obtain ⟨hExact,hSet⟩ := hOrd pp hSmall hF
      exact ⟨hExact ▸ hSet,hExact ▸ smallStage.2⟩

/-- Entire odd conjunct on one actual retained place list. The only
nonstructural inputs are the signed-minor valuation data and the two
narrow external ingredients: actual tame ratio witnesses and the single
first-coefficient statement on the integral flag. -/
theorem actual_odd_at_places {q a : ℤ} (hn : StrictMono n) (hx : ∀ i, 0<x i)
    (hit : ∀ i, (x i)^2=a+q*(n i:ℤ)) (cp : IsCoprime a q) (dv : (8:ℤ) ∣ q)
    (Q : GlobalFinitePlaces F V) (D : Lifts F n x) (coh : CoherentSquare D)
    (ex : Set ℕ) (keep : (↑(OddSum.arithmeticSupport (x 4).toNat n) : Set ℕ) ⊆ ex)
    [Fintype (Q.retainedPlaces (finalPlaceCoordinate D) ex)]
    (C : F → V → Option ℝ) (dyadic : F×F → V → ℝ)
    (Tame : V → F → ℕ → Prop) (beal : BealFirstCoeff Q C Tame)
    (M : ∀ v : Q.retainedPlaces (finalPlaceCoordinate D) ex, ∀ odd : Q.prime v.val≠2,
      SignedMinorInput D (Q.oddRealOrder v.val odd) (Q.prime v.val))
    (ram : ∀ v : Q.retainedPlaces (finalPlaceCoordinate D) ex, ∀ odd : Q.prime v.val≠2,
      TameRatioWitness Q D v.val odd (M v odd) Tame) :
    let Z := Q.actualPlaceList D ex (commonChartDerivative Q C dyadic)
    0.021*(progressionLogRoot q a (n 4)-pivotLog (fun i => (n i:ℝ))/2) -
      3*log (oddComplement (windowProductNat n):ℝ)/8 -
      pivotLog (fun i => (n i:ℝ))/8 ≤ finalPivotMean D Z.terms.Gfun := by
  let der := commonChartDerivative Q C dyadic
  let Z := Q.actualPlaceList D ex der
  let start := actualStart hn hx hit D
  exact odd_at_common_places hn hx hit cp dv D Z (fun v => Q.isPrime v.val)
    (fun v => (Q.mass_pos v.val).le)
    (fun _ h => actualWindow_oddFiber D ex der h)
    (actualWindow_arithmeticSupport D ex der keep)
    (fun v odd => actualOddTable coh start (M v odd))
    (fun v odd => rowBound_actual_places Q D coh start ex C dyadic Tame beal v odd
      (M v odd) (ram v odd))

end
end StrongRudin.FixedPivot.OddHandoff

namespace StrongRudin.FixedPivot.OddHandoff
open Real Finset StrongRudin.Archimedean StrongRudin RealOrder WithZero
noncomputable section
variable {F : Type*} [Field F] [CharZero F] {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

omit [CharZero F] in
/-- Feed the six nonzero actual pair orders into the already verified
residue-gauge width theorem. The unused diagonal is synthetic only
because no same-slot minor enters the width. -/
theorem actualWidth_from_gauged_pairs (D : Lifts F n x) (R : RealOrder F)
    (Q : Valuation F ℤᵐ⁰) (y : Fin 4 → F) (c : F) (σ : Pivot) (s : Signs) (p : ℕ)
    (nz : ∀ i j, i≠j → actualMinor x σ.val (D.z σ.val) s i j≠0)
    (hm : ∀ i j, i≠j →
      R.ν (actualMinor x σ.val (D.z σ.val) s i j) =
        oddPairOrder ((x 4).toNat.factorization p:ℝ)
          (slotVal n p σ i) (slotVal n p σ j) (gapVal n p σ i j)
          (gaugeEquiv Q y c s i) (gaugeEquiv Q y c s j)) :
    actualWidth D R (σ,s) =
      modelWidth n (x 4).toNat p σ ((residueGauge Q y c s).2) := by
  let Δ := fun i j => oddPairOrder ((x 4).toNat.factorization p:ℝ)
    (slotVal n p σ i) (slotVal n p σ j) (gapVal n p σ i j)
    (gaugeEquiv Q y c s i) (gaugeEquiv Q y c s j)
  let M := fun i j : Fin 4 => if i=j then Δ i j else R.ν (mi D (σ,s) i j)
  have orient (i j) : M i j=Δ i j := by
    by_cases h : i=j
    · simp [M,h]
    · simpa only [M,if_neg h,mi,Δ] using hm i j h
  have H := width_orders_of_pair_orders Q y c s n (x 4).toNat p σ M orient
  have pair_eq := (triple_field D (σ,s)).1
  have third_eq := (triple_field D (σ,s)).2
  have nz' (i j : Fin 4) (h : i≠j) : mi D (σ,s) i j≠0 := nz i j h
  change R.localWidth (fieldPair x D.z (liftIndex (σ,s)))=_
  unfold localWidth values width3
  dsimp only
  rw [third_eq,pair_eq]
  dsimp only
  rw [R.mul (nz' 0 1 (by decide)) (nz' 2 3 (by decide)),
      R.mul (nz' 0 2 (by decide)) (nz' 1 3 (by decide)),
      R.mul (nz' 0 3 (by decide)) (nz' 1 2 (by decide))]
  simp only [M,show (0:Fin 4)≠1 by decide,show (2:Fin 4)≠3 by decide,
    show (0:Fin 4)≠2 by decide,show (1:Fin 4)≠3 by decide,
    show (0:Fin 4)≠3 by decide,show (1:Fin 4)≠2 by decide,if_false] at H
  rw [← H]
  ac_rfl

end
end StrongRudin.FixedPivot.OddHandoff

namespace StrongRudin.FixedPivot.OddHandoff
open Real Finset StrongRudin.Archimedean StrongRudin
noncomputable section

abbrev CanonOddField (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) : Type :=
  ↥(CanonicalRadicalField.field n x).toIntermediateField

abbrev canonOddPlaces (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) :
    GlobalFinitePlaces (CanonOddField n x) (NumberField.FinitePlace (CanonOddField n x)) :=
  GlobalFinitePlaces.ofNumberField (CanonOddField n x)

abbrev CanonOddWindow (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) (ex : Set ℕ) :=
  (canonOddPlaces n x).retainedPlaces (finalPlaceCoordinate (CanonicalRadicalField.lifts n x))
    (oddWindowExceptional ex n x)

@[instance_reducible] def canonicalOddFintype {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0<x i) (hit : ∀ i, (x i)^2=a+q*(n i:ℤ))
    (ex : Set ℕ) (he : ex.Finite) : Fintype (CanonOddWindow n x ex) :=
  ((canonOddPlaces n x).actualPlaceList_finite hn hx hit (CanonicalRadicalField.lifts n x)
    (oddWindowExceptional ex n x) (oddWindowExceptional_finite ex he)).fintype

set_option maxHeartbeats 550000 in
set_option linter.style.haveILetI false in
/-- Canonical finite Galois number field, arithmetic-support augmentation,
and actual place list. No choice of field, place function, radical
coherence, support proof, mass law, or finite enumeration is an input. -/
theorem canonical_odd_conjunct {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0<x i)
    (hit : ∀ i, (x i)^2=a+q*(n i:ℤ)) (cp : IsCoprime a q) (dv : (8:ℤ) ∣ q)
    (ex : Set ℕ) (he : ex.Finite)
    (C : CanonOddField n x → NumberField.FinitePlace (CanonOddField n x) → Option ℝ)
    (dyadic : (CanonOddField n x × CanonOddField n x) →
      NumberField.FinitePlace (CanonOddField n x) → ℝ)
    (Tame : NumberField.FinitePlace (CanonOddField n x) → CanonOddField n x → ℕ → Prop)
    (beal : BealFirstCoeff (canonOddPlaces n x) C Tame)

    (M : ∀ v : CanonOddWindow n x ex, ∀ odd : (canonOddPlaces n x).prime v.val≠2,
      SignedMinorInput (CanonicalRadicalField.lifts n x)
        ((canonOddPlaces n x).oddRealOrder v.val odd) ((canonOddPlaces n x).prime v.val))
    (ram : ∀ v : CanonOddWindow n x ex, ∀ odd : (canonOddPlaces n x).prime v.val≠2,
      TameRatioWitness (canonOddPlaces n x) (CanonicalRadicalField.lifts n x) v.val odd
        (M v odd) Tame) :
    letI : Fintype (CanonOddWindow n x ex) := canonicalOddFintype hn hx hit ex he
    let D := CanonicalRadicalField.lifts n x
    let Q := canonOddPlaces n x
    let Z := Q.actualPlaceList D (oddWindowExceptional ex n x) (commonChartDerivative Q C dyadic)
    0.021*(progressionLogRoot q a (n 4)-pivotLog (fun i => (n i:ℝ))/2) -
      3*log (oddComplement (windowProductNat n):ℝ)/8 -
      pivotLog (fun i => (n i:ℝ))/8 ≤ finalPivotMean D Z.terms.Gfun := by
  letI : Fintype (CanonOddWindow n x ex) := canonicalOddFintype hn hx hit ex he
  exact actual_odd_at_places hn hx hit cp dv (canonOddPlaces n x) _ (canonicalSquare n x)
    (oddWindowExceptional ex n x) (fun _ m => Or.inr m) C dyadic Tame beal M ram

end
end StrongRudin.FixedPivot.OddHandoff
