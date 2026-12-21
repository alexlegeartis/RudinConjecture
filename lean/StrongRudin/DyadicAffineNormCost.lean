import StrongRudin.DyadicSelectedIntegralFirstBound

namespace StrongRudin.Numeric.Concrete
open StrongRudin.FixedPivot
open scoped NumberField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
variable (v : NumberField.FinitePlace F)
local instance affineNormPrime (v : NumberField.FinitePlace F) :
    Fact (ActualCompletion.prime v).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local notation "C" => ActualCompletion.pC v

/-- The actual dyadic scalar 4 has the norm needed for the affine gain. -/
theorem actual_dyadic_four_norm (hp : ActualCompletion.prime v = 2) :
    ‖(4:C)‖ = (1/4:ℝ) := by
  let p := ActualCompletion.prime v
  have hp' : p.Prime := GlobalFinitePlaces.rationalPrime_prime v
  have hq : ‖(4:C)‖ = ‖(4:ℚ_[p])‖ := by
    have h := PadicComplex.norm_extends' p (4:ℚ_[p])
    change ‖algebraMap ℚ_[p] C (4:ℚ_[p])‖ = _ at h
    rwa [map_ofNat] at h
  rw [hq]
  have hn : ((4:ℕ):ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (by decide)
  change ‖((4:ℕ):ℚ_[p])‖ = (1/4:ℝ)
  rw [Padic.norm_eq_zpow_neg_valuation hn,Padic.valuation_natCast,← Nat.factorization_def (n:=4) hp']
  change (ActualCompletion.prime v:ℝ)^(-(Nat.factorization 4 (ActualCompletion.prime v):ℤ)) = _
  rw [hp]
  have k : (4:ℕ).factorization 2 = 2 := Nat.factorization_pow_self (n:=2) Nat.prime_two
  rw [k]
  norm_num

theorem dyadicIntegralFirstBound_quarter :
    (1/4:ℝ)*dyadicIntegralFirstBound = Real.exp ((271/64:ℝ)*Real.log 2) := by
  unfold dyadicIntegralFirstBound
  rw [neg_mul, Real.exp_neg]
  field_simp

/-- The factor 4 in the affine differential removes exactly the extra
factor in the first-coefficient bound on integral coordinate elements. -/
theorem dyadic_affine_norm_cost (hp : ActualCompletion.prime v = 2)
    {t B dt ds : C} (ht : ‖t‖ ≤ 1) (hdt : ‖dt‖ ≤ dyadicIntegralFirstBound)
    (defect : ‖B^2*ds - (4:C)*(t^2-1)*dt‖ ≤ 1) :
    ‖B‖^2*‖ds‖ ≤ Real.exp ((271/64:ℝ)*Real.log 2) := by
  have hgoal : 1 ≤ Real.exp ((271/64:ℝ)*Real.log 2) := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num)))
  have ht1 : ‖t^2-1‖ ≤ 1 := by
    have h := IsUltrametricDist.norm_add_le_max (t^2) (-(1:C))
    rw [← sub_eq_add_neg,norm_neg,norm_one,norm_pow] at h
    exact h.trans (max_le (pow_le_one₀ (norm_nonneg _) ht) le_rfl)
  have hd : ‖(4:C)*(t^2-1)*dt‖ ≤ Real.exp ((271/64:ℝ)*Real.log 2) := by
    rw [norm_mul,norm_mul,actual_dyadic_four_norm v hp,
        ← dyadicIntegralFirstBound_quarter]
    have hx : (1/4:ℝ)*‖t^2-1‖ ≤ 1/4 := by linarith only [ht1]
    exact mul_le_mul hx hdt (norm_nonneg _) (by norm_num)
  calc
    ‖B‖^2*‖ds‖ = ‖B^2*ds‖ := by rw [norm_mul,norm_pow]
    _ = ‖(B^2*ds-(4:C)*(t^2-1)*dt)+(4:C)*(t^2-1)*dt‖ := by
      rw [sub_add_cancel]
    _ ≤ _ := (IsUltrametricDist.norm_add_le_max _ _).trans
      (max_le (defect.trans hgoal) hd)

end
end StrongRudin.Numeric.Concrete

#print axioms StrongRudin.Numeric.Concrete.actual_dyadic_four_norm
#print axioms StrongRudin.Numeric.Concrete.dyadic_affine_norm_cost
