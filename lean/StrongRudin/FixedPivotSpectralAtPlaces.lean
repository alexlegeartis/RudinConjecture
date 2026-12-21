import StrongRudin.FixedPivotStableIngress
import StrongRudin.FixedPivotRationalMark

namespace StrongRudin.FixedPivot.NumberFieldWindow
open Real Finset StrongRudin.Archimedean
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
variable {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

/-- The two external spectral estimates evaluated at one actual mark.
The place contributions and their integrals are shared by both estimates. -/
structure MarkSpectralInput (D : Lifts F n x) (ex : Set ℕ)
    (der : F×F → NumberField.FinitePlace F → ℝ) [Fintype (WindowPlace D ex)]
    (u : MarkIndex) where
  pv : WindowPlace D ex → ℝ → ℝ
  Gamma : ℝ
  integrable : ∀ v, IntervalIntegrable
    (fun t => pv v t/t^2) MeasureTheory.volume 1 SpectralSlice.T
  isolated : let Z := placeList D ex der; let p := finalMark D u
    ∀ v t, t ∈ Set.Ioo (1:ℝ) SpectralSlice.T →
      SpectralSlice.I₂ (Z.c p v) (Z.d p v)
        (t*SpectralSlice.activeWeight (Z.p v) (Z.c p v)) ≤ pv v t
  stable : let Z := placeList D ex der; let p := finalMark D u
    SpectralSlice.StableOneMark (fun i => (5/7)*SpectralSlice.groupedContact Z.mass Z.p
      (Z.c p) (Z.flag p) i) (minpoly ℚ (p.1/p.2)).natDegree →
    (∑ v, Z.mass v*((∫ t in 1..SpectralSlice.T, pv v t/t^2)-
        SpectralSlice.S*SpectralSlice.activeWeight (Z.p v) (Z.c p v))) ≤
      SpectralSlice.ell*(2*Z.terms.commonHeight (fun w : IP F => w.embedding)
        (fun w => w.mult) (windowMixedLog D ex der) p+SpectralSlice.correction Gamma)
  margin : SpectralSlice.correction Gamma ≤ -0.7

/-- Both the rational and nonrational marks, on the identical actual window. -/
theorem actual_pointwise_spec_of_spectral_input {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ k, 0 < x k) (hit : ∀ k, (x k)^2=a+q*n k)
    (D : Lifts F n x) (ex : Set ℕ)
    (der : F×F → NumberField.FinitePlace F → ℝ) [Fintype (WindowPlace D ex)]
    (u : MarkIndex) (H : MarkSpectralInput D ex der u) :
    let Z := placeList D ex der
    let p := finalMark D u
    Z.terms.oddPayoff p+Z.terms.dyadicPayoff p ≤
      2*Z.terms.commonHeight (fun w : IP F => w.embedding) (fun w => w.mult)
        (windowMixedLog D ex der) p-0.7 := by
  let Z := placeList D ex der
  let p := finalMark D u
  let G (v : WindowPlace D ex) := ∫ t in 1..SpectralSlice.T, H.pv v t/t^2
  have hc (v : WindowPlace D ex) : 0 ≤ Z.c p v :=
    (GlobalFinitePlaces.ofNumberField F).markDepth_nonneg v.val _ _
  have hLayer (v : WindowPlace D ex) :
      SpectralSlice.kernelArea (Z.c p v) (Z.d p v)
          (SpectralSlice.activeWeight (Z.p v) (Z.c p v)) ≤ G v := by
    apply SpectralSlice.actual_isolatedLayer_ingress (hc v) (min_le_left _ _) _
      (H.pv v) (H.integrable v) (H.isolated v)
    have hc' := hc v
    unfold SpectralSlice.activeWeight
    split <;> positivity
  have hdeg : 0 < (minpoly ℚ (p.1/p.2)).natDegree :=
    minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := ℚ) (p.1/p.2))
  exact Z.pointwise_spec (fun w : IP F => w.embedding) (fun w => w.mult)
    (windowMixedLog D ex der) p _ hdeg hc (fun v => min_le_left _ _)
    (fun v => ((GlobalFinitePlaces.ofNumberField F).mass_pos v.val).le)
    G H.Gamma hLayer H.stable (actual_contact_of_hits hn hx hit D ex der u)
    (actual_rational_stop_of_hits hn hx hit D ex der u) H.margin

/-- Average the pointwise estimate over every legal two-step radical choice. -/
theorem actual_spectral_conjunct {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ k, 0 < x k) (hit : ∀ k, (x k)^2=a+q*n k)
    (cp : IsCoprime a q) (dv : 8 ∣ q)
    (D : Lifts F n x) (ex : Set ℕ)
    (der : F×F → NumberField.FinitePlace F → ℝ) [Fintype (WindowPlace D ex)]
    (H : ∀ u : MarkIndex, MarkSpectralInput D ex der u) :
    let Z := placeList D ex der
    finalPivotMean D Z.terms.Gfun + finalPivotMean D Z.terms.Bfun +
      progressionLogRoot q a (n 4) +
        (log (oddComplement (windowProductNat n))-pivotLog (fun i => n i))/12 ≤
      2*value q a n-0.7 := by
  let Z := placeList D ex der
  apply fixed_pivot_spec_from_places hn hx hit cp dv D (fun w : IP F => w.embedding)
    (fun w => w.mult) archWeight_pos (dyadicLog D ex der) Z.terms
  intro j u t v ht hv
  obtain ⟨i,hi⟩ := finalMark_cover D u ht hv
  change Z.terms.oddPayoff (stepPair (D.r' (liftIndex u) t) v) +
    Z.terms.dyadicPayoff (stepPair (D.r' (liftIndex u) t) v) ≤
      2*Z.terms.commonHeight (fun w : IP F => w.embedding) (fun w => w.mult)
        (windowMixedLog D ex der) (stepPair (D.r' (liftIndex u) t) v)-0.7
  rw [← hi]
  exact actual_pointwise_spec_of_spectral_input hn hx hit D ex der i (H i)

end
end StrongRudin.FixedPivot.NumberFieldWindow
