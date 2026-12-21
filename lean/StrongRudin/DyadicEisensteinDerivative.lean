import StrongRudin.DyadicSelectedTower
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace StrongRudin.Numeric

/-- Wronskians of the three coordinate quadratics of the second fourth-root map.
Both possible orders are obtained by antisymmetry. -/
theorem fourth_coordinate_wronskians {R : Type*} [CommRing R] (t : R) :
    (t+1)^2*(4*t) - (2*(t^2+1))*(2*(t+1)) = 4*(t^2-1) ∧
    (-(t-1)^2)*(4*t) - (2*(t^2+1))*(-2*(t-1)) = 4*(t^2-1) ∧
    (-(t-1)^2)*(2*(t+1)) - (t+1)^2*(-2*(t-1)) = 4*(t^2-1) := by
  constructor
  · ring
  constructor <;> ring

/-- Term valuations of an Eisenstein derivative cannot coincide
when the coefficient valuations lie in (1/4)Z and term exponents lie in [0,f). -/
theorem eisenstein_derivative_term_lt_ne_real {f i j : ℕ} {a b : ℤ}
    (hf : 0 < f) (hij : i < j) (hj : j < f) :
    (a:ℝ)/4 + (i:ℝ)/(4*f) ≠ (b:ℝ)/4 + (j:ℝ)/(4*f) := by
  intro h
  have hfq : (0:ℝ)<f := by exact_mod_cast hf
  field_simp [hfq.ne'] at h
  have hh : (a:ℝ)*f + i = (b:ℝ)*f+j := by linarith only [h]
  have hi : (a*(f:ℤ)+(i:ℤ)) = b*f+j := by exact_mod_cast hh
  have h₀ : (0:ℤ)<f := by exact_mod_cast hf
  have h₁ : (i:ℤ)<j := by exact_mod_cast hij
  have h₂ : (j:ℤ)<f := by exact_mod_cast hj
  by_cases hab : a ≤ b
  · have hmul := mul_le_mul_of_nonneg_right hab h₀.le
    linarith only [hi,h₁,hmul]
  · have ab : b+1 ≤ a := by omega
    have hmul := mul_le_mul_of_nonneg_right ab h₀.le
    have hi' : (0:ℤ) ≤ i := by positivity
    nlinarith only [hi,hmul,h₂,hi']

#print axioms fourth_coordinate_wronskians
#print axioms eisenstein_derivative_term_lt_ne_real
end StrongRudin.Numeric

namespace StrongRudin.Numeric
open Polynomial

/-- For a monic polynomial over the actual normalized dyadic base,
the coefficient lattice places nonzero derivative terms in distinct
valuation classes. This turns the leading term's valuation into an
upper bound on the valuation of the full evaluated derivative. -/
theorem dyadic_eisenstein_eval_derivative_bound {E : Type*} [Field E] [CharZero E]
    (p : E[X]) (hp : p.Monic) (hf : 0 < p.natDegree)
    (pi : E) (norm : E → ℝ) (zero : norm 0 = 0) (neg : ∀ x, norm (-x) = norm x)
    (ultra : ∀ x y, norm (x+y) ≤ max (norm x) (norm y)) (leadVal : ℝ)
    (leading : norm ((p.natDegree:E)*pi^(p.natDegree-1)) = Real.exp (-leadVal))
    (terms : ∀ i ∈ p.support, 0 < i → ∃ a : ℤ,
      norm (p.coeff i * (i:E) * pi^(i-1)) =
        Real.exp (-((a:ℝ)/4+((i-1:ℕ):ℝ)/(4*p.natDegree)))) :
    Real.exp (-leadVal) ≤ norm (p.derivative.eval pi) := by
  classical
  let s := p.support.filter (fun i => 0 < i)
  let term := fun i : ℕ => p.coeff i * (i:E) * pi^(i-1)
  have htop : p.natDegree ∈ s := Finset.mem_filter.mpr
    ⟨natDegree_mem_support_of_nonzero hp.ne_zero,hf⟩
  have hsum : p.derivative.eval pi = ∑ i ∈ s, term i := by
    rw [derivative_eval]
    change (∑ i ∈ p.support, term i) = _
    symm
    unfold s
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : 0 < i
    · simp [h]
    · have i0 : i = 0 := by omega
      simp [i0,term]
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s (fun i => norm (term i)) ⟨_,htop⟩
  have hnormtop : norm (term p.natDegree) = Real.exp (-leadVal) := by
    unfold term
    rw [show p.coeff p.natDegree = 1 from hp, one_mul, leading]
  have jp : 0 < norm (term j) :=
    (hnormtop.symm ▸ Real.exp_pos _).trans_le (hmax _ htop)
  have unique (i : ℕ) (hi : i ∈ s.erase j) : norm (term i) < norm (term j) := by
    have hne := (Finset.mem_erase.mp hi).1
    have hi := (Finset.mem_erase.mp hi).2
    have si := Finset.mem_filter.mp hi
    have sj := Finset.mem_filter.mp hj
    obtain ⟨a,ha⟩ := terms i si.1 si.2
    obtain ⟨b,hb⟩ := terms j sj.1 sj.2
    have ile : i ≤ p.natDegree := le_natDegree_of_mem_supp _ si.1
    have jle : j ≤ p.natDegree := le_natDegree_of_mem_supp _ sj.1
    refine lt_of_le_of_ne (hmax i hi) ?_
    intro he
    change norm (p.coeff i * (i:E) * pi^(i-1)) = _ at he
    change _ = norm (p.coeff j * (j:E) * pi^(j-1)) at he
    rw [ha,hb,Real.exp_eq_exp] at he
    have hh : (a:ℝ)/4 + ((i-1:ℕ):ℝ)/(4*p.natDegree) =
        (b:ℝ)/4 + ((j-1:ℕ):ℝ)/(4*p.natDegree) := neg_injective he
    rcases lt_or_gt_of_ne hne with h|h
    · exact eisenstein_derivative_term_lt_ne_real hf (show i - 1 < j - 1 by omega) (by omega) hh
    · exact eisenstein_derivative_term_lt_ne_real hf (show j - 1 < i - 1 by omega) (by omega) hh.symm
  rw [hsum,dyadic_norm_sum_eq_unique_max norm zero neg ultra s term j hj jp unique]
  exact hnormtop ▸ hmax _ htop

#print axioms dyadic_eisenstein_eval_derivative_bound
end StrongRudin.Numeric

namespace StrongRudin.Numeric

/-- Turn the Eisenstein leading-term inequality and the Beal defect
bound on p'(pi) D(pi) into the additive valuation bound on D(pi). -/
theorem dyadic_uniformizer_derivative_from_defect
    {E : Type*} [Field E] (norm : E → ℝ)
    (mul : ∀ x y, norm (x*y) = norm x * norm y)
    {D dp : E} {leadVal dVal : ℝ}
    (hD : norm D = Real.exp (-dVal))
    (hlead : Real.exp (-leadVal) ≤ norm dp)
    (hdefect : norm (dp*D) ≤ Real.exp 2)
    (hcut : 2 + leadVal ≤ 25/4) :
    -(25/4:ℝ) ≤ dVal := by
  have h := (mul_le_mul_of_nonneg_right hlead (show 0 ≤ norm D by rw [hD]; positivity)).trans
    (show norm dp * norm D ≤ Real.exp 2 by rwa [← mul])
  rw [hD, ← Real.exp_add, Real.exp_le_exp] at h
  linarith only [h,hcut]

#print axioms dyadic_uniformizer_derivative_from_defect
end StrongRudin.Numeric
