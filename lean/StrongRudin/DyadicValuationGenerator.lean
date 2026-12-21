import StrongRudin.DyadicRestrictedValuation

namespace StrongRudin.Numeric
open WithZero
noncomputable section

/-- A largest subunit generates all nonzero values, even when the
selected subfield's value group is strictly smaller than the ambient one. -/
theorem raw_value_group_generated
    {L : Type*} [Field L] (W : Valuation L ℤᵐ⁰) (π : L)
    (h₁ : W π < 1) (h₀ : W π ≠ 0)
    (hmax : ∀ u : L, W u < 1 → W u ≤ W π)
    (y : L) (hy : y ≠ 0) :
    ∃ k : ℤ, W y = (W π)^k := by
  have hπ : π ≠ 0 := (W.ne_zero_iff).mp h₀
  have hyv := (W.ne_zero_iff).mpr hy
  let d := -(W π).log
  let t := -(W y).log
  have hd : 0 < d := by
    have H := (WithZero.log_lt_log h₀ (by simp : (1:ℤᵐ⁰) ≠ 0)).mpr h₁
    simpa only [d,WithZero.log_one,neg_pos] using H
  let k := t/d
  let r := t%d
  have hr : 0 ≤ r := Int.emod_nonneg _ hd.ne'
  have hr' : r < d := Int.emod_lt_of_pos _ hd
  have htt : r + d*k=t := Int.emod_add_mul_ediv _ _
  let z := y/π^k
  have hz : z ≠ 0 := div_ne_zero hy (zpow_ne_zero _ hπ)
  have hzv := (W.ne_zero_iff).mpr hz
  have hlog : (W z).log = -r := by
    change (W (y/π^k)).log = -r
    rw [map_div₀,map_zpow₀,WithZero.log_div hyv (zpow_ne_zero _ h₀),WithZero.log_zpow,
      Int.zsmul_eq_mul]
    have ht : (W y).log = -t := by simp [t]
    have hd' : (W π).log = -d := by simp [d]
    rw [ht,hd']
    linear_combination htt
  have hzval : W z = exp (-r) := (exp_log hzv).symm.trans (congrArg exp hlog)
  have hr0 : r = 0 := by
    by_contra hr0
    have hp : 0 < r := hr.lt_of_ne (Ne.symm hr0)
    have hlt : W z < 1 := by
      rw [hzval,← exp_zero,exp_lt_exp]
      omega
    have hsv : W z ≤ W π := hmax z hlt
    have hlogle := (WithZero.log_le_log hzv h₀).mpr hsv
    rw [hlog] at hlogle
    have hd' : (W π).log = -d := by simp [d]
    rw [hd'] at hlogle
    omega
  refine ⟨k,?_⟩
  have hh : W z = 1 := by simp [hzval,hr0]
  change W (y/π^k) = 1 at hh
  rw [map_div₀,map_zpow₀] at hh
  exact (div_eq_one_iff_eq (zpow_ne_zero _ h₀)).mp hh

#print axioms StrongRudin.Numeric.raw_value_group_generated

end
end StrongRudin.Numeric
