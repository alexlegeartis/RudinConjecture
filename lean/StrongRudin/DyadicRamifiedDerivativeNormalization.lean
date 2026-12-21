import StrongRudin.DyadicEisensteinDerivative
import StrongRudin.DyadicCpEmbedding

namespace StrongRudin.Numeric
open Polynomial Real
noncomputable section

/-- Reuse the existing fractional-valuation noncancellation certificate
on the normalization n ↦ n^(1/log 2) of the selected Cp norm. -/
theorem dyadic_mapped_derivative_norm_lower
    {T C : Type*} [Field T] [CharZero T] [NormedField C] [IsUltrametricDist C]
    (j : T →+* C) (p : T[X]) (hm : p.Monic) (he : 0 < p.natDegree)
    (pi : T) (lead : ℝ)
    (hlead : ‖j ((p.natDegree:T)*pi^(p.natDegree-1))‖ = exp (-lead*log 2))
    (hterms : ∀ i ∈ p.support, 0 < i → ∃ a : ℤ,
      ‖j (p.coeff i * (i:T) * pi^(i-1))‖ =
        exp (-((a:ℝ)/4+((i-1:ℕ):ℝ)/(4*p.natDegree))*log 2)) :
    exp (-lead*log 2) ≤ ‖j (p.derivative.eval pi)‖ := by
  have hl : 0 < log (2:ℝ) := log_pos (by norm_num)
  have hi : 0 < (log (2:ℝ))⁻¹ := inv_pos.mpr hl
  let N (x : T) := ‖j x‖ ^ ((log (2:ℝ))⁻¹)
  have expInv (x : ℝ) : exp (x*log 2)^((log (2:ℝ))⁻¹) = exp x := by
    rw [rpow_def_of_pos (exp_pos _), log_exp,mul_assoc,mul_inv_cancel₀ hl.ne',mul_one]
  have nz : N 0 = 0 := by simp only [N,map_zero,norm_zero,zero_rpow hi.ne']
  have nn (x : T) : N (-x) = N x := by simp [N]
  have nu (x y : T) : N (x+y) ≤ max (N x) (N y) := by
    change ‖j (x+y)‖^(log (2:ℝ))⁻¹ ≤ max (‖j x‖^(log (2:ℝ))⁻¹) (‖j y‖^(log (2:ℝ))⁻¹)
    rw [map_add]
    rcases le_or_gt ‖j x‖ ‖j y‖ with a|a
    · have H := (IsUltrametricDist.norm_add_le_max (j x) (j y)).trans (max_eq_right a).le
      exact (rpow_le_rpow (norm_nonneg _) H hi.le).trans (le_max_right _ _)
    · have H := (IsUltrametricDist.norm_add_le_max (j x) (j y)).trans (max_eq_left a.le).le
      exact (rpow_le_rpow (norm_nonneg _) H hi.le).trans (le_max_left _ _)
  have hNlead : N ((p.natDegree:T)*pi^(p.natDegree-1)) = exp (-lead) := by
    change _ ^ ((log (2:ℝ))⁻¹) = _
    rw [hlead,expInv]
  have hNterms (i : ℕ) (hs : i ∈ p.support) (h0 : 0 < i) :
      ∃ a : ℤ, N (p.coeff i * (i:T) * pi^(i-1)) =
        exp (-((a:ℝ)/4+((i-1:ℕ):ℝ)/(4*p.natDegree))) := by
    obtain ⟨a,ha⟩ := hterms i hs h0
    refine ⟨a,?_⟩
    change _ ^ ((log (2:ℝ))⁻¹) = _
    rw [ha,expInv]
  have bound := dyadic_eisenstein_eval_derivative_bound p hm he pi N nz nn nu lead hNlead hNterms
  apply (rpow_le_rpow_iff (exp_nonneg _) (norm_nonneg _) hi).mp
  rw [expInv]
  exact bound

#print axioms StrongRudin.Numeric.dyadic_mapped_derivative_norm_lower

end
end StrongRudin.Numeric
