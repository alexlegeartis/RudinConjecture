import StrongRudin.FixedPivotOddRestrictedTower
import StrongRudin.OddActualKummerGcd
import StrongRudin.OddActualSquareIndex

namespace StrongRudin.FixedPivot.ActualCompletion
open StrongRudin.Numeric.Concrete IsDedekindDomain NumberField WithZero
open scoped NumberField StrongRudin.FixedPivot.ActualCompletion IntermediateField
noncomputable section

variable {K M F : Type*} [Field K] [Field M] [Field F]
variable [NumberField K] [NumberField M] [NumberField F]
variable (v : NumberField.FinitePlace F)

local instance restrictedArithPrime (v : NumberField.FinitePlace F) : Fact (prime v).Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

theorem restrictedPlace_four_not_mem [Algebra K F] (odd : prime v ≠ 2) :
    (4:𝓞 K) ∉ (restrictedPlace (K:=K) v).maximalIdeal.asIdeal := by
  let u := restrictedPlace (K:=K) v
  let p := prime u
  intro H
  have hInt : (4:ℤ) ∈ GlobalFinitePlaces.contractedIdeal u := by
    change algebraMap ℤ (𝓞 K) 4 ∈ u.maximalIdeal.asIdeal
    simpa only [map_ofNat] using H
  have eq : Ideal.span {(p:ℤ)} = GlobalFinitePlaces.contractedIdeal u :=
    (Int.span_natAbs (Submodule.IsPrincipal.generator (GlobalFinitePlaces.contractedIdeal u))).trans
      (Ideal.span_singleton_generator (GlobalFinitePlaces.contractedIdeal u))
  rw [← eq,Ideal.mem_span_singleton] at hInt
  have d4 : p∣(4:ℕ) := Int.natCast_dvd_natCast.mp hInt
  have hpr : p.Prime := GlobalFinitePlaces.rationalPrime_prime u
  have d2 : p∣(2:ℕ) := by
    have hh : p∣(2:ℕ)*2 := d4
    exact (hpr.dvd_mul.mp hh).elim id id
  have p2 : p=2 := ((Nat.dvd_prime Nat.prime_two).mp d2).resolve_left hpr.ne_one
  exact odd ((restrictedPlace_prime (K:=K) v).symm.trans p2)

theorem restrictedPlace_raw_of_normalized [Algebra K F] {a : K} (ha : a≠0)
    {k : ℤ}
    (h : -Real.log ‖inducingEmbedding v (algebraMap K F a)‖ =
      (k:ℝ)/(NumberFieldWeights.e (restrictedPlace (K:=K) v):ℝ)*Real.log (prime v:ℝ)) :
    -((restrictedPlace (K:=K) v).maximalIdeal.valuation K a).log=k := by
  let u := restrictedPlace (K:=K) v
  let : v.maximalIdeal.asIdeal.LiesOver u.maximalIdeal.asIdeal := restrictedPlace_liesOver v
  have nz : algebraMap K F a ≠ 0 := (map_ne_zero _).mpr ha
  change _ = (k:ℝ)/(NumberFieldWeights.e u:ℝ)*Real.log (prime v:ℝ) at h
  have hpu : NumberFieldWeights.p u = prime v := restrictedPlace_prime (K:=K) v
  rw [inducingEmbedding_normalized v nz,NumberFieldWeights.normalized_restrict_tower u v ha,
    NumberFieldWeights.normalized_eq_raw_exponent u ha,hpu] at h
  have hp : Real.log (prime v:ℝ) ≠ 0 := ((GlobalFinitePlaces.ofNumberField F).prime_log_pos v).ne'
  have he : (NumberFieldWeights.e u:ℝ)≠0 := by exact_mod_cast (NumberFieldWeights.e_pos u).ne'
  rw [← neg_mul,← neg_div,neg_neg] at h
  have E := mul_right_cancel₀ hp h
  have E' := (div_left_inj' he).mp E
  exact_mod_cast E'

theorem restrictedPlace_abs_index_tower
    [Algebra K M] [Algebra M F] [Algebra K F] [IsScalarTower K M F] :
    NumberFieldWeights.e (restrictedPlace (K:=M) v) =
      NumberFieldWeights.e (restrictedPlace (K:=K) v) *
      (restrictedPlace (K:=M) v).maximalIdeal.asIdeal.ramificationIdx (𝓞 K) := by
  let u := restrictedPlace (K:=K) v
  let w := restrictedPlace (K:=M) v
  let : w.maximalIdeal.asIdeal.LiesOver u.maximalIdeal.asIdeal :=
    restrictedPlace_tower_liesOver (K:=K) (M:=M) v
  have : FaithfulSMul (𝓞 K) (𝓞 M) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr (RingOfIntegers.algebraMap.injective K M)
  exact Ideal.ramificationIdx_tower (R:=ℤ) u.maximalIdeal.asIdeal w.maximalIdeal.asIdeal

end
end StrongRudin.FixedPivot.ActualCompletion

#print axioms StrongRudin.FixedPivot.ActualCompletion.restrictedPlace_four_not_mem
#print axioms StrongRudin.FixedPivot.ActualCompletion.restrictedPlace_raw_of_normalized
#print axioms StrongRudin.FixedPivot.ActualCompletion.restrictedPlace_abs_index_tower
