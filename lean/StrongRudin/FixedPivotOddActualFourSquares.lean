import StrongRudin.FixedPivotOddGlobalSquareAdjoin
import StrongRudin.FixedPivotOddRestrictedRaw
import StrongRudin.FixedPivotOddFourSquareAdjunction
import StrongRudin.FixedPivotOddDegreeOne

namespace StrongRudin.FixedPivot.OddLeafRamification
open ActualCompletion
open scoped NumberField
noncomputable section
variable {F : Type*} [Field F] [NumberField F]

/-- The four actual square roots are adjoined inside the original
number field. At each step, the selected place is the restriction of
the same ambient place. -/
theorem actualFourSquareAdjunction
    (v : NumberField.FinitePlace F) (odd : prime v ≠ 2)
    (Ds : Fin 4 → ℕ) (ts : Fin 4 → F)
    (hn : ∀ i, Ds i ≠ 0) (hs : ∀ i, (ts i)^2 = (Ds i : F)) :
    ∃ K : IntermediateField ℚ F,
      letI : NumberField K := NumberField.of_intermediateField K
      let e := NumberFieldWeights.e (restrictedPlace (K:=K) v)
      (∀ i, ts i ∈ K) ∧ ¬prime v∣e ∧
        ((∑ i, (Ds i).factorization (prime v)) ≤ 1 →
          e = (∑ i, (Ds i).factorization (prime v)) + 1) := by
  classical
  let idx (K : IntermediateField ℚ F) : ℕ :=
    letI : NumberField K := NumberField.of_intermediateField K
    NumberFieldWeights.e (restrictedPlace (K:=K) v)
  let a (i : Fin 4) : ℕ := (Ds i).factorization (prime v)
  have base : idx ⊥ = 1 := NumberFieldWeights.botIntermediate_index_one v
  have step (K : IntermediateField ℚ F) (i : Fin 4) :
      ∃ M : IntermediateField ℚ F, ts i ∈ M ∧
        (∀ j, ts j ∈ K → ts j ∈ M) ∧
        idx M = idx K * (if (2:ℤ) ∣ (idx K:ℤ)*(a i:ℤ) then 1 else 2) := by
    let : NumberField K := NumberField.of_intermediateField K
    let M := globalSimpleAdjoin K (ts i)
    refine ⟨M,(globalSimpleAdjoin_gen K (ts i)).property,?_,?_⟩
    · intro j hj
      exact globalSimpleAdjoin_le K (ts i) hj
    have hz : (Ds i : K) ≠ 0 := by exact_mod_cast hn i
    have hsq : (ts i)^2 = algebraMap K F (Ds i : K) := by
      rw [map_natCast,hs]
    exact globalSquareAdjoin_absIndex_of_raw_scale v odd K (Ds i : K) hz
      (ts i) hsq (a i : ℤ) (restrictedPlace_raw_nat_factorization (K:=K) v (Ds i) (hn i))
  obtain ⟨K,mem,he⟩ := fourSquareAdjunction idx (fun M i => ts i∈M)
    (fun i => (a i : ℤ)) ⊥ base step
  let : NumberField K := NumberField.of_intermediateField K
  change ∃ M : IntermediateField ℚ F, (∀ i, ts i∈M) ∧ ¬prime v∣idx M ∧
    ((∑ i, a i)≤1 → idx M=(∑ i, a i)+1)
  refine ⟨K,mem,?_,?_⟩
  · have hp := GlobalFinitePlaces.rationalPrime_prime v
    rw [he]
    split
    · exact fun h => odd ((Nat.dvd_prime Nat.prime_two).mp h |>.resolve_left hp.ne_one)
    · exact fun h => hp.ne_one (Nat.dvd_one.mp h)
  · intro low
    exact he.trans (fourSquareAdjunction_low_index a low)

end
end StrongRudin.FixedPivot.OddLeafRamification

#print axioms StrongRudin.FixedPivot.OddLeafRamification.actualFourSquareAdjunction
