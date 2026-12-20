import StrongRudin.FixedPivotSpectral
import StrongRudin.SpectralKernelArea

namespace StrongRudin.FixedPivot
open Real Finset StrongRudin.Archimedean

/-- One actual common list of finite places, with degree weights retained.
A complete lowest-valuation chart and its first-order value give c,d;
their spectral payoffs are computed from those same coordinates below. -/
structure CommonPlaceList (F P : Type*) where
  mass : P → ℝ
  p : P → ℕ
  c : (F×F) → P → ℝ
  d : (F×F) → P → ℝ
  flag : (F×F) → P → Fin 3
  rawLog : P → F → ℝ

variable {F P : Type*} [Field F] [Fintype P]

namespace CommonPlaceList
variable (Z : CommonPlaceList F P)

noncomputable def dyadicNorm (u : F×F) : ℝ :=
  ∑ v : P with Z.p v=2, Z.mass v*max (Z.rawLog v u.1) (Z.rawLog v u.2)

noncomputable def dyadicCoord (a : F) : ℝ :=
  ∑ v : P with Z.p v=2, Z.mass v*Z.rawLog v a

/-- Normalize rational integers at the dyadic place fiber; the
sum-to-one input refers to the whole fiber, not a chosen embedding. -/
noncomputable def dyadicCoordinateLog
    (prod : ∀ v, Z.p v=2 → ∀ {a b : F}, a ≠ 0 → b ≠ 0 →
      Z.rawLog v (a*b) = Z.rawLog v a+Z.rawLog v b)
    (neg : ∀ v, Z.p v=2 → ∀ {a : F}, a ≠ 0 → Z.rawLog v (-a)=Z.rawLog v a)
    (natlog : ∀ v, Z.p v=2 → ∀ k : ℕ, 0 < k →
      Z.rawLog v (k:F) = -(k.factorization 2:ℝ)*log 2)
    (weight : ∑ v : P with Z.p v=2, Z.mass v = 1) :
    DyadicCoordinateLog F := by
  refine ⟨Z.dyadicCoord,?_,?_,?_⟩
  · intro a b ha hb
    unfold dyadicCoord
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro v hv
    rw [prod v (mem_filter.mp hv).2 ha hb,mul_add]
  · intro a ha
    unfold dyadicCoord
    apply sum_congr rfl
    intro v hv
    rw [neg v (mem_filter.mp hv).2 ha]
  · intro k hk
    unfold dyadicCoord
    let Q := fun v : P => Z.p v=2
    calc
      _ = ∑ v : P with Q v, Z.mass v * (-(k.factorization 2:ℝ)*log 2) := by
        apply sum_congr rfl
        intro v hv
        rw [natlog v (mem_filter.mp hv).2 k hk]
      _ = _ := by rw [← sum_mul,weight,one_mul]

/-- The exact spectral kernel of the same place data. -/
noncomputable def payoff (u : F×F) (v : P) : ℝ :=
  SpectralSlice.payoff (Z.p v) (Z.c u v) (Z.d u v)

noncomputable def terms : FinitePlaceTerms F :=
  {
    oddPayoff := fun u => ∑ v : P with Z.p v≠2, Z.mass v * Z.payoff u v
    dyadicPayoff := fun u => ∑ v : P with Z.p v=2, Z.mass v * Z.payoff u v
    oddHeight := fun u => ∑ v : P with Z.p v≠2, Z.mass v * (Z.c u v/3)
    dyadicLogNorm := Z.dyadicNorm
  }

omit [Field F] in
theorem splitPayoff (u : F×F) :
    Z.terms.oddPayoff u + Z.terms.dyadicPayoff u =
      ∑ v, Z.mass v*Z.payoff u v := by
  unfold terms
  simpa only [not_ne_iff] using sum_filter_add_sum_filter_not (univ : Finset P)
    (fun v => Z.p v≠2) (fun v => Z.mass v*Z.payoff u v)

/-- The actual evaluated pointwise spectral bound for one mark, using
the same G/B definitions as the five-hit estimate. -/
theorem pointwise_spec {I : Type*} [Fintype I] (φ : I → F →+* ℂ) (w : I → ℕ)
    (j : MixedLog F) (u : F×F) (degree : ℕ) (degpos : 0 < degree)
    (hc : ∀ v, 0 ≤ Z.c u v) (hd : ∀ v, Z.d u v ≤ Z.c u v)
    (masspos : ∀ v, 0 ≤ Z.mass v) (G : P → ℝ) (Gamma : ℝ)
    (layer2_4 : ∀ v, SpectralSlice.kernelArea (Z.c u v) (Z.d u v)
        (SpectralSlice.activeWeight (Z.p v) (Z.c u v)) ≤ G v)
    (stable2_1 :
      SpectralSlice.StableOneMark
        (fun f => (5/7)*SpectralSlice.groupedContact Z.mass Z.p (Z.c u) (Z.flag u) f) degree →
      (∑ v, Z.mass v * (G v - SpectralSlice.S *
        SpectralSlice.activeWeight (Z.p v) (Z.c u v))) ≤
        SpectralSlice.ell*(2*Z.terms.commonHeight φ w j u + SpectralSlice.correction Gamma))
    (contact : ∀ i, SpectralSlice.groupedContact Z.mass Z.p (Z.c u) (Z.flag u) i ≤
      Z.terms.commonHeight φ w j u + SpectralSlice.S)
    (rational : degree=1 →
      (∃ p₀ ≥ 3, (∑ v : P with Z.p v=p₀, Z.mass v) = 1 ∧
        ∀ v, Z.p v=p₀ → 2*log (p₀:ℝ) ≤ Z.c u v) ∨
      ((log 12)/2 ≤ 2*Z.terms.commonHeight φ w j u ∧
        ∀ v, ¬ (Z.p v ≠ 2 ∧ log (Z.p v) < Z.c u v)))
    (constant : SpectralSlice.correction Gamma ≤ -0.7) :
    Z.terms.oddPayoff u+Z.terms.dyadicPayoff u ≤ 2*Z.terms.commonHeight φ w j u-0.7 := by
  rw [Z.splitPayoff]
  exact SpectralSlice.single_mark_evaluated_slice Z.mass Z.p (Z.c u) (Z.d u) G
    (Z.flag u) degpos masspos hc hd layer2_4 stable2_1 contact rational constant

end CommonPlaceList
end StrongRudin.FixedPivot
#print axioms StrongRudin.FixedPivot.CommonPlaceList.dyadicCoordinateLog
#print axioms StrongRudin.FixedPivot.CommonPlaceList.pointwise_spec
