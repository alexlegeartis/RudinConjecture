import StrongRudin.TraceRank
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! A trace estimate for a finite real matrix whose columns are fixed by
a symmetric idempotent. SpanningRank constructs the projection for any
finite generating family. -/
namespace StrongRudin
open Finset

private theorem row_sq {K : ℕ} (hk : 0 < K) (f : Fin K → ℝ)
    (i : Fin K) {μ D : ℝ} (diag : f i = μ)
    (off : ∀ j, i ≠ j → |f j| ≤ D/K) :
    ∑ j, (f j)^2 ≤ μ^2 + D^2/K := by
  have kp : (0:ℝ) < K := by exact_mod_cast hk
  have h : (∑ j ∈ univ.erase i, f j ^ 2) ≤ K * (D/K)^2 := by
    calc
      _ ≤ ∑ _j ∈ univ.erase i, (D/K)^2 := by
        apply sum_le_sum
        intro j hj
        have h := off j (mem_erase.mp hj).1.symm
        simpa using pow_le_pow_left₀ (abs_nonneg (f j)) h 2
      _ ≤ ∑ _j : Fin K, (D/K)^2 :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) (by intros; positivity)
      _ = _ := by simp
  rw [← add_sum_erase _ _ (mem_univ i), diag]
  apply add_le_add le_rfl
  exact h.trans_eq (by field_simp)

/-- The trace and the entrywise bounds imply the numerical rank estimate
for any symmetric idempotent P fixing F and of trace r. -/
theorem rank_from_projection {K s r : ℕ} {μ D : ℝ}
    (hk : 249 ≤ K) (hks : K ≤ 8*s) (hrs : r ≤ s+1)
    (hD : D = 2*Real.log K - (2*Real.log 2 - Real.log 3))
    (hm : (s:ℝ)*Real.log s ≤ K*μ)
    (F P : Fin K → Fin K → ℝ)
    (diag : ∀ i, F i i = μ)
    (off : ∀ i j, i ≠ j → |F i j| ≤ D/K)
    (symm : ∀ i j, P i j = P j i)
    (idem : ∀ i j, (∑ l, P i l * P l j) = P i j)
    (fixes : ∀ i j, (∑ l, P i l * F l j) = F i j)
    (tr : (∑ i, P i i) = (r:ℝ)) :
    K ≤ r + 3 := by
  apply rank_from_trace hk hks hrs hD hm
  have pos : 0 < K := by omega
  have kp : (0:ℝ) < K := by exact_mod_cast pos
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin K × Fin K))
    (fun a => P a.1 a.2) (fun a => F a.1 a.2)
  simp only [Fintype.sum_prod_type] at h
  have pair (i : Fin K) : (∑ j, P j i * F j i) = μ := by
    rw [← diag i, ← fixes i i]
    exact sum_congr rfl fun j _ => congrArg (· * F j i) (symm j i)
  have normP (i : Fin K) : (∑ j, (P i j)^2) = P i i := by
    nth_rw 1 [← idem i i]
    exact sum_congr rfl fun j _ => by rw [sq, symm j i]
  have normF : (∑ i, ∑ j, F i j ^ 2) ≤ (K:ℝ)*μ^2 + D^2 := by
    calc
      _ ≤ ∑ _i : Fin K, (μ^2 + D^2/K) := sum_le_sum fun i _ =>
        row_sq pos (F i) i (diag i) (off i)
      _ = _ := by simp; field_simp
  rw [sum_comm (f := fun i j => P i j * F i j)] at h
  simp only [pair, normP, tr, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_left normF (by positivity))

end StrongRudin
