import StrongRudin.FixedPivotDyadicSum
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace StrongRudin.Numeric

/-- Finite integral power-basis expansion: the Beal rule writes the
derivative as coefficient terms, uniformizer terms, and an integral
error. This lemma performs the actual quantitative passage from pi to t. -/
theorem dyadic_integral_expansion_derivative_bound {E : Type*} [Field E]
    (norm : E → ℝ) (zero : norm 0 = 0)
    (ultra : ∀ x y, norm (x+y) ≤ max (norm x) (norm y))
    (mul : ∀ x y, norm (x*y) = norm x * norm y)
    (nonneg : ∀ x, 0 ≤ norm x)
    {pi Dpi Dt err : E} (f : ℕ) (coeff dcoeff : Fin f → E)
    (hpowers : ∀ i : ℕ, norm (pi^i) ≤ 1)
    (hc : ∀ i, norm (coeff i) ≤ 1)
    (hi : ∀ i : Fin f, norm (i.val:E) ≤ 1)
    (hDc : ∀ i, norm (dcoeff i) ≤ Real.exp 2)
    (hp : norm Dpi ≤ Real.exp (25/4))
    (he : norm err ≤ 1)
    (hexpansion : Dt =
      (∑ i : Fin f, dcoeff i * pi^i.val) +
      (∑ i : Fin f, coeff i * (i.val:E) * pi^(i.val-1) * Dpi) + err) :
    norm Dt ≤ Real.exp (25/4) := by
  have one : (1:ℝ) ≤ Real.exp (25/4) := by
    rw [← Real.exp_zero]; exact Real.exp_le_exp.mpr (by norm_num)
  have two : Real.exp 2 ≤ Real.exp (25/4) := Real.exp_le_exp.mpr (by norm_num)
  have prod (x y : E) (hx : norm x ≤ 1) (hy : norm y ≤ Real.exp (25/4)) :
      norm (x*y) ≤ Real.exp (25/4) := by
    rw [mul]
    simpa only [one_mul] using mul_le_mul hx hy (nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have sum_bound (s : Finset (Fin f)) (p : Fin f → E)
      (h : ∀ i, norm (p i) ≤ Real.exp (25/4)) :
      norm (∑ i ∈ s, p i) ≤ Real.exp (25/4) := by
    induction s using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty,zero] using (Real.exp_pos (25/4)).le
    | @insert i s his ih =>
      rw [Finset.sum_insert his]
      exact (ultra _ _).trans (max_le (h i) ih)
  have a := sum_bound Finset.univ (fun i => dcoeff i * pi^i.val) (fun i => by
    rw [mul_comm]
    exact prod _ _ (hpowers _) ((hDc i).trans two))
  have ic (i : Fin f) : norm (coeff i * (i.val:E)) ≤ 1 := by
    rw [mul]
    have h := mul_le_mul (hc i) (hi i) (nonneg _) (by norm_num : (0:ℝ) ≤ 1)
    simpa using h
  have icp (i : Fin f) : norm (coeff i * (i.val:E)*pi^(i.val-1)) ≤ 1 := by
    rw [mul]
    have h := mul_le_mul (ic i) (hpowers (i.val-1)) (nonneg (pi^(i.val-1))) (by norm_num : (0:ℝ) ≤ 1)
    simpa using h
  have b := sum_bound Finset.univ (fun i => coeff i * (i.val:E) * pi^(i.val-1) * Dpi)
    (fun i => prod _ _ (icp i) hp)
  rw [hexpansion]
  exact (ultra _ _).trans (max_le ((ultra _ _).trans (max_le a b)) (he.trans one))

/-- The coordinate derivative cap supplies the pointwise premise used by
actual_dyadic_conjunct; the normalizing log is positive. -/
theorem dyadic_actual_local_scalar {d m N der : ℝ}
    (hd : -(17/4)-2*m ≤ d) (hN : N ≤ -m*Real.log 2)
    (hder : d*Real.log 2 ≤ der) :
    -(17/4)*Real.log 2+2*N ≤ der := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h := mul_le_mul_of_nonneg_right hd hlog
  linarith only [h,hN,hder]

#print axioms dyadic_integral_expansion_derivative_bound
#print axioms dyadic_actual_local_scalar
end StrongRudin.Numeric

namespace StrongRudin.FixedPivot.NumberFieldWindow
open Real StrongRudin.Numeric StrongRudin.Archimedean

theorem actual_dyadic_from_coordinate_datum {F : Type*} [Field F] [NumberField F]
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} (D : Lifts F n x) (ex : Set ℕ)
    (der : F×F → NumberField.FinitePlace F → ℝ) [Fintype (WindowPlace D ex)]
    (coord : ∀ (u : MarkIndex) (v : WindowPlace D ex),
      let Z := placeList D ex der
      let z := finalMark D u
      Z.p v = 2 → ∃ d m : ℝ, -(17/4)-2*m ≤ d ∧
        max (Z.rawLog v z.1) (Z.rawLog v z.2) ≤ -m*log 2 ∧ d*log 2 ≤ der z v.val) :
    let Z := placeList D ex der
    (-(17/4)*log 2 ≤ finalPivotMean D Z.terms.Bfun) := by
  apply actual_dyadic_conjunct D ex der
  intro u v
  dsimp only
  intro hp
  obtain ⟨d,m,hd,hN,hder⟩ := coord u v hp
  exact dyadic_actual_local_scalar hd hN hder

#print axioms actual_dyadic_from_coordinate_datum
end StrongRudin.FixedPivot.NumberFieldWindow
