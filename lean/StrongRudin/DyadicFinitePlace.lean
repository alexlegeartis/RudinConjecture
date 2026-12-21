import StrongRudin.DyadicSelectedTower
import Mathlib.NumberTheory.RamificationInertia.Valuation

open scoped IntermediateField

namespace StrongRudin.Numeric
open WithZero WithZeroMulInt IsDedekindDomain

noncomputable def expNorm {L : Type*} [Field L] (v : Valuation L ℤᵐ⁰) (x : L) : ℝ :=
  if v x = 0 then 0 else Real.exp ((v x).log : ℝ)

theorem expNorm_zero {L : Type*} [Field L] (v : Valuation L ℤᵐ⁰) :
    expNorm v 0 = 0 := by simp [expNorm]

theorem expNorm_neg {L : Type*} [Field L] (v : Valuation L ℤᵐ⁰) (x : L) :
    expNorm v (-x) = expNorm v x := by rw [expNorm, expNorm, v.map_neg]

theorem expNorm_mono {L : Type*} [Field L] (v : Valuation L ℤᵐ⁰) {x y : L}
    (h : v x ≤ v y) : expNorm v x ≤ expNorm v y := by
  by_cases hx : v x = 0
  · simp [expNorm,hx]; split <;> positivity
  · have hy : v y ≠ 0 := fun e => hx (le_antisymm (e ▸ h) (by exact zero_le))
    simp only [expNorm,hx,hy,if_false,Real.exp_le_exp]
    exact_mod_cast (WithZero.log_le_log hx hy).mpr h

theorem expNorm_ultra {L : Type*} [Field L] (v : Valuation L ℤᵐ⁰) (x y : L) :
    expNorm v (x+y) ≤ max (expNorm v x) (expNorm v y) := by
  rcases le_total (v x) (v y) with h|h
  · exact (expNorm_mono v ((v.map_add x y).trans (max_eq_right h).le)).trans (le_max_right _ _)
  · exact (expNorm_mono v ((v.map_add x y).trans (max_eq_left h).le)).trans (le_max_left _ _)

theorem finite_place_uniformizer_normalized
    {A B K L : Type*}
    [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.IsTorsionFree A B]
    [Field K] [Field L] [Algebra K L]
    [Algebra A K] [IsFractionRing A K] [Algebra A L] [IsScalarTower A K L]
    [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal] :
    ∃ pi : L, w.valuation L pi = exp (-1:ℤ) ∧
      ∀ c : K, c ≠ 0 → ∃ k : ℤ, ∀ i : Fin (v.asIdeal.ramificationIdx' w.asIdeal),
        expNorm (w.valuation L) (c • pi^i.val) =
          Real.exp (-((v.asIdeal.ramificationIdx' w.asIdeal:ℕ)*(k:ℝ)+(i.val:ℝ))) := by
  obtain ⟨pi,hpi⟩ := w.valuation_exists_uniformizer L
  refine ⟨pi,hpi,?_⟩
  intro c hc
  refine ⟨-(v.valuation K c).log, ?_⟩
  intro i
  have hvc : v.valuation K c ≠ 0 := by simpa using hc
  unfold expNorm
  simp only [Algebra.smul_def, map_mul, map_pow, ← v.valuation_liesOver L w, hpi]
  have hvpi : exp (-1:ℤ) ≠ 0 := by simp
  rw [if_neg (mul_ne_zero (pow_ne_zero _ hvc) (pow_ne_zero _ hvpi)),
    WithZero.log_mul (pow_ne_zero _ hvc) (pow_ne_zero _ hvpi),
    WithZero.log_pow, WithZero.log_pow, WithZero.log_exp]
  simp only [nsmul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_one]
  congr 1
  ring

#print axioms finite_place_uniformizer_normalized
end StrongRudin.Numeric

namespace StrongRudin.Numeric
open WithZero WithZeroMulInt IsDedekindDomain

theorem selected_tower_finite_place_ramification_le16
    {K L A B : Type*} [Field K] [Field L] [Algebra K L]
    {a : K} {x y : L} (hx : x^4 = algebraMap K L a)
    {b : K⟮x⟯} (hy : y^4 = algebraMap K⟮x⟯ L b)
    [CommRing A] [IsDedekindDomain A] [CommRing B] [IsDedekindDomain B]
    [Algebra A B] [Module.IsTorsionFree A B]
    [Algebra A K] [IsFractionRing A K] [Algebra A K⟮x⟯⟮y⟯]
    [IsScalarTower A K K⟮x⟯⟮y⟯]
    [Algebra B K⟮x⟯⟮y⟯] [IsFractionRing B K⟮x⟯⟮y⟯]
    [IsScalarTower A B K⟮x⟯⟮y⟯]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum B) [w.asIdeal.LiesOver v.asIdeal] :
    v.asIdeal.ramificationIdx' w.asIdeal ≤ 16 := by
  obtain ⟨pi,_,hep⟩ := finite_place_uniformizer_normalized
    (K:=K) (L:=K⟮x⟯⟮y⟯) v w
  exact ramification_le_sixteen_for_selected_ratio_roots hx hy _ pi _
    (expNorm_zero _) (expNorm_neg _) (expNorm_ultra _) hep

#print axioms selected_tower_finite_place_ramification_le16
end StrongRudin.Numeric
