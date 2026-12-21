import StrongRudin.FixedPivotCompletionWeights
import StrongRudin.FixedPivotNumberFieldContact
import StrongRudin.SpectralIntegralActual

namespace StrongRudin.FixedPivot
open Real Finset StrongRudin.Archimedean
noncomputable section

namespace NumberFieldWindow

variable {F : Type*} [Field F] [NumberField F]
variable {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

def flagAlpha (i : Fin 3) : ℤ×ℤ :=
  if i=0 then (0,1) else if i=1 then (1,1) else (1,0)
def flagBeta (i : Fin 3) : ℤ×ℤ :=
  if i=0 then (1,0) else if i=1 then (-1,0) else (0,1)

theorem flag_unimodular (i : Fin 3) :
    |(flagAlpha i).1*(flagBeta i).2-(flagAlpha i).2*(flagBeta i).1|=1 := by
  fin_cases i <;> norm_num [flagAlpha,flagBeta]

variable (w : NumberField.FinitePlace F)

private def NL (x : F) := (GlobalFinitePlaces.ofNumberField F).normalized w x

def chartT (z : F×F) : F :=
  if NL w z.1 < NL w z.2 then z.1/z.2
  else if NL w z.2 < NL w z.1 then z.2/z.1 else (z.2-z.1)/z.2

def chartScale (z : F×F) : F :=
  if NL w z.2 < NL w z.1 then z.1 else z.2

/-- The exact primitive chart used by the three rational flags.
At ordinary reduction the equal-log chart is also primitive; its flag
has weight zero, and its coordinate is 1−z. -/
theorem chart_row (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) :
    let t := chartT w (a,b)
    let s := chartScale w (a,b)
    let i := (GlobalFinitePlaces.ofNumberField F).markFlag w (a,b)
    a=s*((flagAlpha i).1+t*(flagBeta i).1) ∧
    b=s*((flagAlpha i).2+t*(flagBeta i).2) := by
  rcases lt_trichotomy (NL w a) (NL w b) with h|h|h
  · have h₂ := not_lt_of_gt h
    unfold NL at h h₂
    simp [chartT,chartScale,GlobalFinitePlaces.markFlag,NL,h,h₂,flagAlpha,flagBeta]
    field_simp [hb]
  · unfold NL at h
    simp [chartT,chartScale,GlobalFinitePlaces.markFlag,NL,h,flagAlpha,flagBeta]
    field_simp [hb]
    ring
  · have h₂ := not_lt_of_gt h
    unfold NL at h h₂
    simp [chartT,chartScale,GlobalFinitePlaces.markFlag,NL,h,h₂,flagAlpha,flagBeta]
    field_simp [ha]

private theorem ratio_log {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    NL w (a/b)=NL w a-NL w b := by
  have h := (GlobalFinitePlaces.ofNumberField F).normalized_mul w (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ _ hb] at h
  change NL w a=NL w (a/b)+NL w b at h
  linarith only [h]

/-- The chart parameter for Lemma 2.4 is in the nonnegative valuation
ring and has exactly the marked depth c, in log-p units. -/
theorem chart_depth (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : b-a ≠ 0) :
    -(NL w (chartT w (a,b))) = (GlobalFinitePlaces.ofNumberField F).markDepth w a b := by
  let P := GlobalFinitePlaces.ofNumberField F
  have t₁ : b+-(b-a) ≠ 0 := by simpa [sub_eq_add_neg,add_comm] using ha
  have t₂ : (b-a)+a ≠ 0 := by simpa using hb
  have t₃ : b+ -a ≠ 0 := by simpa [sub_eq_add_neg] using hc
  have e₁ := P.normalized_triangle w t₁
  have e₂ := P.normalized_triangle w t₂
  have e₃ := P.normalized_triangle w t₃
  rw [show b+-(b-a)=a by ring,P.normalized_neg] at e₁
  rw [sub_add_cancel,max_comm] at e₂
  rw [← sub_eq_add_neg,P.normalized_neg,max_comm] at e₃
  change NL w a ≤ max (NL w b) (NL w (b-a)) at e₁
  change NL w b ≤ max (NL w a) (NL w (b-a)) at e₂
  change NL w (b-a) ≤ max (NL w a) (NL w b) at e₃
  change -(NL w (chartT w (a,b))) =
    max (NL w a) (NL w b)-min (min (NL w a) (NL w b)) (NL w (b-a))
  rcases lt_trichotomy (NL w a) (NL w b) with h|h|h
  · have e : NL w (b-a)=NL w b := le_antisymm (e₃.trans_eq (max_eq_right h.le))
      ((le_max_iff.mp e₂).resolve_left (not_le_of_gt h))
    simp [chartT,h,ratio_log w ha hb,e,max_eq_right h.le,min_eq_left h.le]
  · have e : NL w (b-a)≤NL w b := by simpa [h] using e₃
    simp [chartT,h,ratio_log w hc hb,min_eq_right e]
  · have e : NL w (b-a)=NL w a := le_antisymm (e₃.trans_eq (max_eq_left h.le))
      ((le_max_iff.mp e₁).resolve_left (not_le_of_gt h))
    simp [chartT,not_lt_of_gt h,h,ratio_log w hb ha,e,max_eq_left h.le,min_eq_right h.le,min_eq_left h.le]

theorem chart_parameter_ne_zero (a b : F) (ha : a ≠ 0) (hb : b ≠ 0) (hc : b-a ≠ 0) :
    chartT w (a,b) ≠ 0 := by
  unfold chartT
  split_ifs <;> exact div_ne_zero (by assumption) (by assumption)

/-- Choice-independence of the clipped first-order valuation, including
an identically zero differential (valued +∞). This is the exact
consequence of Beal Lemma 4.1's integral difference of ∂log t. -/
theorem clipped_jet_agrees {L : Type*} [Field L] (ν : L → WithTop ℝ)
    (νneg : ∀ a, ν (-a)=ν a)
    (νadd : ∀ a b, min (ν a) (ν b) ≤ ν (a+b))
    {δ₁ δ₂ : L} {c : ℝ} (h : (c:WithTop ℝ) ≤ ν (δ₁-δ₂)) :
    min (c:WithTop ℝ) (ν δ₁) = min (c:WithTop ℝ) (ν δ₂) := by
  have h₁ := νadd (δ₁-δ₂) δ₂
  have h₂ := νadd (-(δ₁-δ₂)) δ₁
  rw [sub_add_cancel] at h₁
  rw [show -(δ₁-δ₂)+δ₁=δ₂ by ring,νneg] at h₂
  apply le_antisymm
  · exact le_min (min_le_left _ _) ((min_le_min h le_rfl).trans h₂)
  · exact le_min (min_le_left _ _) ((min_le_min h le_rfl).trans h₁)

/-- Actual pointwise OAI interface for nonrational terminal marks.
Only the named external isolated-layer and stable spectral statements
remain parameters; the heavy branch uses the proved true contact bound. -/
theorem nonrational_actual_spec {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ k, 0 < x k) (hit : ∀ k, (x k)^2=a+q*n k)
    (D : Lifts F n x) (ex : Set ℕ)
    (der : F×F → NumberField.FinitePlace F → ℝ) [Fintype (WindowPlace D ex)]
    (u : MarkIndex) (degree : ℕ) (degree_nonrational : 2 ≤ degree)
    (G : WindowPlace D ex → ℝ) (Gamma : ℝ)
    (isolated2_4 : let Z := placeList D ex der; let p := finalMark D u
      ∀ v, SpectralSlice.kernelArea (Z.c p v) (Z.d p v)
        (SpectralSlice.activeWeight (Z.p v) (Z.c p v)) ≤ G v)
    (stable2_1 : let Z := placeList D ex der; let p := finalMark D u
      SpectralSlice.StableOneMark (fun i => (5/7)*SpectralSlice.groupedContact Z.mass Z.p
        (Z.c p) (Z.flag p) i) degree →
      (∑ v, Z.mass v*(G v-SpectralSlice.S*SpectralSlice.activeWeight (Z.p v) (Z.c p v))) ≤
      SpectralSlice.ell*(2*Z.terms.commonHeight (fun w : IP F => w.embedding)
        (fun w => w.mult) (windowMixedLog D ex der) p+SpectralSlice.correction Gamma))
    (margin : SpectralSlice.correction Gamma ≤ -0.7) :
    let Z := placeList D ex der
    let p := finalMark D u
    Z.terms.oddPayoff p+Z.terms.dyadicPayoff p ≤
      2*Z.terms.commonHeight (fun w : IP F => w.embedding) (fun w => w.mult)
        (windowMixedLog D ex der) p-0.7 := by
  exact (placeList D ex der).pointwise_spec (fun w : IP F => w.embedding) (fun w => w.mult)
    (windowMixedLog D ex der) (finalMark D u) degree (by omega)
    (fun v => (GlobalFinitePlaces.ofNumberField F).markDepth_nonneg v.val _ _)
    (fun v => min_le_left _ _)
    (fun v => ((GlobalFinitePlaces.ofNumberField F).mass_pos v.val).le)
    G Gamma isolated2_4 stable2_1 (actual_contact_of_hits hn hx hit D ex der u)
    (fun h => by omega) margin


/-- The paper's slotwise Lemma 2.4 and stable Theorem 2.1 as external
parameters on actual finite place data. In particular the integrated gain
is fixed by the two pivot outputs, and the mark degree is fixed by the
minimal polynomial of the ratio, not by the ambient field degree. -/
theorem actual_spec_from_isolated_pivots {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ k, 0 < x k) (hit : ∀ k, (x k)^2=a+q*n k)
    (D : Lifts F n x) (ex : Set ℕ)
    (der : F×F → NumberField.FinitePlace F → ℝ) [Fintype (WindowPlace D ex)]
    (u : MarkIndex) (degree_nonrational :
      2 ≤ (minpoly ℚ ((finalMark D u).1/(finalMark D u).2)).natDegree)
    (pv : WindowPlace D ex → ℝ → ℝ) (Gamma : ℝ)
    (integrable : ∀ v, IntervalIntegrable
      (fun t => pv v t/t^2) MeasureTheory.volume 1 SpectralSlice.T)
    (isolated2_4 : let Z := placeList D ex der; let p := finalMark D u
      ∀ v t, t ∈ Set.Ioo (1:ℝ) SpectralSlice.T →
        SpectralSlice.I₂ (Z.c p v) (Z.d p v)
          (t*SpectralSlice.activeWeight (Z.p v) (Z.c p v)) ≤ pv v t)
    (stable2_1 : let Z := placeList D ex der; let p := finalMark D u
      SpectralSlice.StableOneMark (fun i => (5/7)*SpectralSlice.groupedContact Z.mass Z.p
        (Z.c p) (Z.flag p) i) (minpoly ℚ (p.1/p.2)).natDegree →
      (∑ v, Z.mass v*((∫ t in 1..SpectralSlice.T, pv v t/t^2)-
          SpectralSlice.S*SpectralSlice.activeWeight (Z.p v) (Z.c p v))) ≤
        SpectralSlice.ell*(2*Z.terms.commonHeight (fun w : IP F => w.embedding)
          (fun w => w.mult) (windowMixedLog D ex der) p+SpectralSlice.correction Gamma))
    (margin : SpectralSlice.correction Gamma ≤ -0.7) :
    let Z := placeList D ex der
    let p := finalMark D u
    Z.terms.oddPayoff p+Z.terms.dyadicPayoff p ≤
      2*Z.terms.commonHeight (fun w : IP F => w.embedding) (fun w => w.mult)
        (windowMixedLog D ex der) p-0.7 := by
  let Z := placeList D ex der
  let p := finalMark D u
  have hLayer (v : WindowPlace D ex) :
      SpectralSlice.kernelArea (Z.c p v) (Z.d p v)
          (SpectralSlice.activeWeight (Z.p v) (Z.c p v)) ≤
        ∫ t in 1..SpectralSlice.T, pv v t/t^2 := by
    have hc : 0 ≤ Z.c p v := (GlobalFinitePlaces.ofNumberField F).markDepth_nonneg v.val _ _
    apply SpectralSlice.actual_isolatedLayer_ingress hc (min_le_left _ _) _ (pv v) (integrable v)
      (isolated2_4 v)
    unfold SpectralSlice.activeWeight
    split <;> positivity
  exact nonrational_actual_spec hn hx hit D ex der u _ degree_nonrational
    (fun v => ∫ t in 1..SpectralSlice.T, pv v t/t^2) Gamma hLayer stable2_1 margin

end NumberFieldWindow
end
end StrongRudin.FixedPivot

#print axioms StrongRudin.FixedPivot.NumberFieldWindow.chart_row
#print axioms StrongRudin.FixedPivot.NumberFieldWindow.chart_depth
#print axioms StrongRudin.FixedPivot.NumberFieldWindow.clipped_jet_agrees
#print axioms StrongRudin.FixedPivot.NumberFieldWindow.actual_spec_from_isolated_pivots
