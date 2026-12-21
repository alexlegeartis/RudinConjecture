import StrongRudin.FixedPivotOddRestrictedArithmetic

namespace StrongRudin.FixedPivot.NumberFieldWeights
open scoped NumberField IntermediateField
noncomputable section

/-- Any place of a degree-one number field has index one, using the
proved total degree weight of the actual prime fiber. -/
theorem index_one_of_finrank_one {F : Type*} [Field F] [NumberField F]
    (v : NumberField.FinitePlace F) (hdeg : Module.finrank ℚ F=1) : e v=1 := by
  classical
  let P := GlobalFinitePlaces.ofNumberField F
  let pf := P.prime_fiber_finite (P.prime v) (P.isPrime v)
  have hmem : v∈pf.toFinset := (Set.Finite.mem_toFinset pf).mpr rfl
  have le : P.mass v≤1 := by
    calc
      _ ≤ ∑ w ∈ pf.toFinset, P.mass w :=
        Finset.single_le_sum (fun w _ => (P.mass_pos w).le) hmem
      _ = _ := P.prime_fiber_weight (P.prime v) (P.isPrime v)
  have H := mass_eq_absolute_ef v
  change P.mass v = _ at H
  rw [H,hdeg,Nat.cast_one,div_one] at le
  have hf : 1 ≤ (f v:ℝ) := by exact_mod_cast f_pos v
  have he : 0≤(e v:ℝ) := by positivity
  have H' : (e v:ℝ)≤1 := by
    calc
      (e v:ℝ) = (e v:ℝ)*1 := (mul_one _).symm
      _ ≤ _ := (mul_le_mul_of_nonneg_left hf he).trans le
  exact Nat.le_antisymm (by exact_mod_cast H') (e_pos v)

theorem botIntermediate_index_one {F : Type*} [Field F] [NumberField F]
    (v : NumberField.FinitePlace F) :
    let K : IntermediateField ℚ F := ⊥
    letI : NumberField K := NumberField.of_intermediateField K
    e (ActualCompletion.restrictedPlace (K:=K) v)=1 := by
  let K : IntermediateField ℚ F := ⊥
  let : NumberField K := NumberField.of_intermediateField K
  apply index_one_of_finrank_one
  exact (IntermediateField.botEquiv ℚ F).toLinearEquiv.finrank_eq.trans (Module.finrank_self ℚ)

end
end StrongRudin.FixedPivot.NumberFieldWeights

#print axioms StrongRudin.FixedPivot.NumberFieldWeights.botIntermediate_index_one
