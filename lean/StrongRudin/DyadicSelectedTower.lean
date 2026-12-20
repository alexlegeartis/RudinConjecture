import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.NormNum

open Polynomial
open scoped IntermediateField

namespace StrongRudin.Numeric

theorem fourth_ratio_adjoin_degree {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a : K} {x : L} (hx : x^4 = algebraMap K L a) :
    Module.finrank K K⟮x⟯ ≤ 4 := by
  let P : K[X] := X^4-C a
  have hP : P.Monic := monic_X_pow_sub_C _ (by decide)
  have he : aeval x P = 0 := by simp [P, hx]
  have hi : IsIntegral K x := ⟨P,hP,he⟩
  rw [IntermediateField.adjoin.finrank hi]
  have hd := Polynomial.natDegree_le_of_dvd (minpoly.dvd K x he) hP.ne_zero
  simpa only [P,natDegree_X_pow_sub_C] using hd

theorem two_selected_ratio_roots_degree {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a : K} {x y : L} (hx : x^4 = algebraMap K L a)
    {b : K⟮x⟯} (hy : y^4 = algebraMap K⟮x⟯ L b) :
    Module.finrank K K⟮x⟯⟮y⟯ ≤ 16 := by
  have h₁ := fourth_ratio_adjoin_degree hx
  have h₂ := fourth_ratio_adjoin_degree hy
  rw [← Module.finrank_mul_finrank K K⟮x⟯ K⟮x⟯⟮y⟯]
  exact Nat.mul_le_mul h₁ h₂

#print axioms two_selected_ratio_roots_degree
end StrongRudin.Numeric

namespace StrongRudin.Numeric

/-- In a nonarchimedean absolute value the unique largest term of a
nonempty finite sum determines the absolute value of the sum. -/
theorem dyadic_norm_sum_eq_unique_max {R : Type*} [AddCommGroup R]
    {ι : Type*} [DecidableEq ι] (norm : R → ℝ)
    (zero : norm 0 = 0) (neg : ∀ x, norm (-x) = norm x)
    (ultra : ∀ x y, norm (x+y) ≤ max (norm x) (norm y))
    (s : Finset ι) (f : ι → R) (head : ι) (hmem : head ∈ s)
    (pos : 0 < norm (f head))
    (unique : ∀ j ∈ s.erase head, norm (f j) < norm (f head)) :
    norm (∑ j ∈ s, f j) = norm (f head) := by
  have small (u : Finset ι)
      (hu : ∀ j ∈ u, norm (f j) < norm (f head)) :
      norm (∑ j ∈ u, f j) < norm (f head) := by
    induction u using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty, zero] using pos
    | @insert a u hau ih =>
      rw [Finset.sum_insert hau]
      exact (ultra _ _).trans_lt (max_lt
        (hu a (Finset.mem_insert_self _ _))
        (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj))))
  let rest := ∑ j ∈ s.erase head, f j
  have hr : norm rest < norm (f head) := small _ unique
  have hsplit : f head + rest = ∑ j ∈ s, f j := by
    rw [← Finset.insert_erase hmem, Finset.sum_insert (Finset.notMem_erase _ _)]
  have hup := ultra (f head) rest
  rw [max_eq_left hr.le] at hup
  have hlo : norm (f head) ≤ norm (f head+rest) := by
    have h := ultra (f head+rest) (-rest)
    rw [add_neg_cancel_right, neg] at h
    by_contra! hnot
    exact (not_lt_of_ge h) (max_lt hnot hr)
  rw [← hsplit]
  exact le_antisymm hup hlo

#print axioms dyadic_norm_sum_eq_unique_max
end StrongRudin.Numeric

namespace StrongRudin.Numeric

/-- Ramification index bound from the normalized absolute-value data:
base coefficients have integral valuations divisible by e, and pi is a uniformizer. -/
theorem ramification_le_degree_of_normalized_powers
    {K L : Type*} [Field K] [Field L] [Algebra K L] [FiniteDimensional K L]
    (e : ℕ) (pi : L) (norm : L → ℝ)
    (zero : norm 0 = 0) (neg : ∀ x, norm (-x) = norm x)
    (ultra : ∀ x y, norm (x+y) ≤ max (norm x) (norm y))
    (normalized : ∀ (c : K), c ≠ 0 → ∃ k : ℤ, ∀ i : Fin e,
      norm (c • pi^i.val) = Real.exp (-(e*(k:ℝ) + (i.val:ℝ)))) :
    e ≤ Module.finrank K L := by
  classical
  have hlin : LinearIndependent K (fun i : Fin e => pi^i.val) := by
    apply Fintype.linearIndependent_iff.mpr
    intro c hsum i
    by_contra hi
    let s : Finset (Fin e) := Finset.univ.filter (fun j => c j ≠ 0)
    let f := fun j : Fin e => c j • pi^j.val
    have hi' : i ∈ s := by simp [s,hi]
    obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image s (fun j => norm (f j)) ⟨i,hi'⟩
    have hjc : c j ≠ 0 := (Finset.mem_filter.mp hj).2
    obtain ⟨kj,hkj⟩ := normalized (c j) hjc
    have jp : 0 < norm (f j) := by change 0 < norm (c j • pi^j.val); rw [hkj]; exact Real.exp_pos _
    have unique (u : Fin e) (hu : u ∈ s.erase j) : norm (f u) < norm (f j) := by
      have huj := (Finset.mem_erase.mp hu).1
      have hus := (Finset.mem_erase.mp hu).2
      obtain ⟨ku,hku⟩ := normalized (c u) (Finset.mem_filter.mp hus).2
      refine lt_of_le_of_ne (hmax u hus) ?_
      intro hn
      change norm (c u • pi^u.val) = norm (c j • pi^j.val) at hn
      rw [hku,hkj,Real.exp_eq_exp] at hn
      have heq : (e:ℤ)*ku + (u.val:ℤ) = (e:ℤ)*kj + (j.val:ℤ) := by
        exact_mod_cast (neg_injective hn)
      have eu : (u.val:ℤ) < e := by exact_mod_cast u.isLt
      have ej : (j.val:ℤ) < e := by exact_mod_cast j.isLt
      have hu0 : 0 ≤ (u.val:ℤ) := by positivity
      have hj0 : 0 ≤ (j.val:ℤ) := by positivity
      have eqk : ku = kj := by
        by_contra hk
        rcases lt_or_gt_of_ne hk with h|h
        · have hh : ku+1 ≤ kj := by omega
          nlinarith only [heq, mul_le_mul_of_nonneg_left hh (show (0:ℤ)≤e by positivity), eu, hj0]
        · have hh : kj+1 ≤ ku := by omega
          nlinarith only [heq, mul_le_mul_of_nonneg_left hh (show (0:ℤ)≤e by positivity), ej, hu0]
      rw [eqk] at heq
      exact huj (Fin.ext (by omega))
    have hnorm := dyadic_norm_sum_eq_unique_max norm zero neg ultra s f j hj jp unique
    have hz : ∑ u ∈ s, f u = 0 := by
      unfold s f
      rw [Finset.sum_filter]
      refine Eq.trans (Finset.sum_congr rfl ?_) hsum
      intro u _
      by_cases hcu : c u = 0 <;> simp [hcu]
    rw [hz,zero] at hnorm
    linarith only [hnorm,jp]
  simpa using hlin.fintype_card_le_finrank

theorem ramification_le_sixteen_for_selected_ratio_roots
    {K L : Type*} [Field K] [Field L] [Algebra K L]
    {a : K} {x y : L} (hx : x^4 = algebraMap K L a)
    {b : K⟮x⟯} (hy : y^4 = algebraMap K⟮x⟯ L b)
    (e : ℕ) (pi : K⟮x⟯⟮y⟯) (norm : K⟮x⟯⟮y⟯ → ℝ)
    (zero : norm 0 = 0) (neg : ∀ x, norm (-x) = norm x)
    (ultra : ∀ x y, norm (x+y) ≤ max (norm x) (norm y))
    (normalized : ∀ (c : K), c ≠ 0 → ∃ k : ℤ, ∀ i : Fin e,
      norm (c • pi^i.val) = Real.exp (-(e*(k:ℝ) + (i.val:ℝ)))) :
    e ≤ 16 := by
  have hxint : IsIntegral K x := ⟨X^4-C a, monic_X_pow_sub_C _ (by decide), by simp [hx]⟩
  have hyint : IsIntegral K⟮x⟯ y := ⟨X^4-C b, monic_X_pow_sub_C _ (by decide), by simp [hy]⟩
  let : FiniteDimensional K K⟮x⟯ := IntermediateField.adjoin.finiteDimensional hxint
  let : FiniteDimensional K⟮x⟯ K⟮x⟯⟮y⟯ := IntermediateField.adjoin.finiteDimensional hyint
  let : FiniteDimensional K K⟮x⟯⟮y⟯ := FiniteDimensional.trans K K⟮x⟯ K⟮x⟯⟮y⟯
  exact (ramification_le_degree_of_normalized_powers e pi norm zero neg ultra normalized).trans
    (two_selected_ratio_roots_degree hx hy)

#print axioms ramification_le_sixteen_for_selected_ratio_roots
#print axioms ramification_le_degree_of_normalized_powers
end StrongRudin.Numeric
