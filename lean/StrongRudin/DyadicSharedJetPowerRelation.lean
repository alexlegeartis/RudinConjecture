import StrongRudin.FixedPivotFontaineSharedJet
import StrongRudin.FixedPivotDyadicSum
import StrongRudin.DyadicIntegralDerivative

namespace StrongRudin.FixedPivot.FontaineBridge
open Real NumberFieldWindow ActualPadicChart OddHandoff StrongRudin.Archimedean
open scoped NumberField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]

/-- The bound is on exactly the representative also used on the spectral
side; zero coefficient uses the existing nonnegative default. -/
theorem dyadic_sharedDerivative_ge_of_representative_norm
    (J : ∀ v : NumberField.FinitePlace F, PlaceJet v)
    (v : NumberField.FinitePlace F) (z : F×F)
    (hp : (Q F).prime v = 2) {B : ℝ} (hB : B ≤ 0)
    (h : ‖(J v).representative (chartT v z)‖ ≤ exp (-B)) :
    B ≤ sharedDerivative J z v := by
  unfold sharedDerivative commonChartDerivative
  rw [dif_neg (not_not_intro hp)]
  unfold spectralChoiceDerivative actualJetValue jetValue
  split
  · exact hB.trans ((Q F).markDepth_nonneg _ _ _)
  · rename_i hn
    change B ≤ -log ‖(J v).representative (chartT v z)‖
    have hlog : log ‖(J v).representative (chartT v z)‖ ≤ -B :=
      (log_le_iff_le_exp (norm_pos_iff.mpr hn)).2 h
    linarith only [hlog]

#print axioms dyadic_sharedDerivative_ge_of_representative_norm
end
end StrongRudin.FixedPivot.FontaineBridge

namespace StrongRudin.Numeric

/-- Specializations of Beal's first-coefficient rule for integral
polynomial relations. This is a source premise, not a derivation law:
the same fixed representative D is used for every integral argument. -/
def BealIntegralPowerRelation {E : Type*} [Field E] (norm : E → ℝ) (D : E → E) : Prop :=
  ∀ (f : ℕ) (a : Fin f → E) (u t : E),
    norm u ≤ 1 → norm t ≤ 1 → (∀ i, norm (a i) ≤ 1) →
    t = ∑ i, a i * u^i.val →
    norm (D t - ((∑ i, D (a i) * u^i.val) +
      (∑ i, a i * (i.val:E) * u^(i.val-1) * D u))) ≤ 1

theorem dyadic_integral_derivative_from_power_relation {E : Type*} [Field E]
    (norm : E → ℝ) (D : E → E) (zero : norm 0 = 0) (one : norm 1 = 1)
    (ultra : ∀ x y, norm (x+y) ≤ max (norm x) (norm y))
    (mul : ∀ x y, norm (x*y) = norm x * norm y)
    (nonneg : ∀ x, 0 ≤ norm x)
    (nat : ∀ n : ℕ, norm (n:E) ≤ 1)
    (source : BealIntegralPowerRelation norm D)
    {pi t : E} (pint : norm pi ≤ 1) (tint : norm t ≤ 1)
    (pder : norm (D pi) ≤ Real.exp (25/4))
    (f : ℕ) (a : Fin f → E) (ha : ∀ i, norm (a i) ≤ 1)
    (ade : ∀ i, norm (D (a i)) ≤ Real.exp 2)
    (ht : t = ∑ i, a i * pi^i.val) : norm (D t) ≤ Real.exp (25/4) := by
  have hpow : ∀ n : ℕ, norm (pi^n) ≤ 1 := by
    intro n
    induction n with
    | zero => simp [one]
    | succ n ih =>
      rw [pow_succ, mul]
      simpa using mul_le_mul ih pint (nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  let err := D t - ((∑ i : Fin f, D (a i) * pi^i.val) +
      (∑ i : Fin f, a i * (i.val:E) * pi^(i.val-1) * D pi))
  have he : norm err ≤ 1 := source f a pi t pint tint ha ht
  apply dyadic_integral_expansion_derivative_bound norm zero ultra mul nonneg
    (pi:=pi) (err:=err) f a (fun i => D (a i)) hpow ha (fun i => nat i.val) ade pder he
  unfold err
  ring

#print axioms dyadic_integral_derivative_from_power_relation
end StrongRudin.Numeric

namespace StrongRudin.FixedPivot.FontaineBridge
open Real NumberFieldWindow ActualPadicChart OddHandoff StrongRudin.Archimedean
open scoped NumberField
noncomputable section
variable {F : Type*} [Field F] [NumberField F]

theorem actual_dyadic_from_shared_chart_norm
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} (D : Lifts F n x) (ex : Set ℕ)
    (J : ∀ v : NumberField.FinitePlace F, PlaceJet v)
    [Fintype (WindowPlace D ex)]
    (normBound : ∀ (u : MarkIndex) (v : WindowPlace D ex),
      let Z := placeList D ex (sharedDerivative J)
      let z := finalMark D u
      Z.p v=2 →
      ‖(J v.val).representative (chartT v.val z)‖ ≤
        exp (-(-(17/4)*log 2 + 2*max (Z.rawLog v z.1) (Z.rawLog v z.2)))) :
    let Z := placeList D ex (sharedDerivative J)
    (-(17/4)*log 2 ≤ finalPivotMean D Z.terms.Bfun) := by
  apply actual_dyadic_conjunct D ex (sharedDerivative J)
  intro u v
  dsimp only
  intro hp
  let z := finalMark D u
  have i := finalMark_integral D u
  have raw0 : max ((Q F).normalized v.val z.1) ((Q F).normalized v.val z.2) ≤ 0 :=
    max_le (normalized_nonpos_of_integral _ i.1) (normalized_nonpos_of_integral _ i.2)
  have hconst : -(17/4:ℝ)*log 2 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by norm_num) (log_nonneg (by norm_num))
  have hb : -(17/4)*log 2 +
      2*max ((Q F).normalized v.val z.1) ((Q F).normalized v.val z.2) ≤ 0 := by
    linarith only [raw0,hconst]
  exact dyadic_sharedDerivative_ge_of_representative_norm J v.val z hp hb (normBound u v hp)

#print axioms actual_dyadic_from_shared_chart_norm
end
end StrongRudin.FixedPivot.FontaineBridge
