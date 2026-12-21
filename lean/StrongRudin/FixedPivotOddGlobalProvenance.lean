import StrongRudin.FixedPivotGlobalSimpleAdjoin

namespace StrongRudin.FixedPivot.OddLeafRamification
open StrongRudin.Archimedean ActualCompletion FontaineBridge
open scoped NumberField IntermediateField StrongRudin.FixedPivot.ActualCompletion
noncomputable section
variable {F : Type*} [Field F] [NumberField F]
local instance globalProvPrime (v : NumberField.FinitePlace F) : Fact (prime v).Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

/-- The selected local field is exactly the image of the completion of
a global intermediate field containing the current ratio. -/
def GlobalProvenance (v : NumberField.FinitePlace F)
    (z : F) (e : ℕ) (S : IndexedField v e) : Prop :=
  ∃ K : IntermediateField ℚ F,
    letI : NumberField K := NumberField.of_intermediateField K
    z∈K ∧ e=NumberFieldWeights.e (restrictedPlace (K:=K) v) ∧
      S.E=restrictedCompletionImage (K:=K) v

theorem four_not_dvd_of_odd_prime {p : ℕ} (hp : p.Prime) (odd : p≠2) : ¬p∣4 := by
  intro H
  have H' : p∣2*2 := H
  have hd : p∣2 := (hp.dvd_mul.mp H').elim id id
  exact odd (((Nat.dvd_prime Nat.prime_two).mp hd).resolve_left hp.ne_one)

set_option maxHeartbeats 650000 in
/-- The physical fourth-root step preserves global origin, so the
ordinary-index law follows from the genuine chosen number-field prime
rather than a claim about arbitrary subfields of Cp. -/
theorem fourthStep_with_globalProvenance (v : NumberField.FinitePlace F)
    (odd : prime v≠2) :
    FourthStepWithProvenance v (GlobalProvenance v) := by
  intro e A z t hprov _mem nz pow k val
  obtain ⟨K,hz,he,hA⟩ := hprov
  let : NumberField K := NumberField.of_intermediateField K
  let L := globalSimpleAdjoin K t
  let : NumberField L := NumberField.of_intermediateField L
  let : Algebra K L := globalSimpleAdjoinAlgebra K t
  let : IsScalarTower K L F := globalSimpleAdjoinTower K t
  let u := restrictedPlace (K:=K) v
  let w := restrictedPlace (K:=L) v
  let a : K := ⟨z,hz⟩
  let b : L := globalSimpleAdjoin_gen K t
  have ba : (algebraMap L F b)=t := globalSimpleAdjoin_gen_eq K t
  have aa : (algebraMap K F a)=z := rfl
  have az : a≠0 := (map_ne_zero (algebraMap K F)).mp (aa.symm ▸ nz)
  have hpow : b^4=algebraMap K L a := by
    apply (algebraMap L F).injective
    rw [map_pow,ba,← IsScalarTower.algebraMap_apply K L F,aa,pow]
  have hgen : K⟮b⟯=⊤ := globalSimpleAdjoin_monogenic K t
  let : w.maximalIdeal.asIdeal.LiesOver u.maximalIdeal.asIdeal :=
    restrictedPlace_tower_liesOver (K:=K) (M:=L) v
  have raw : -(u.maximalIdeal.valuation K a).log=k :=
    restrictedPlace_raw_of_normalized (K:=K) v az (by rw [aa,← he]; exact val)
  have relative := oddActualKummerIndex_gcd u.maximalIdeal w.maximalIdeal
    (restrictedPlace_four_not_mem (K:=K) v odd) a az b hpow hgen
  rw [raw] at relative
  have hd : Nat.gcd 4 k.natAbs∣4 := Nat.gcd_dvd_left _ _
  have abs : NumberFieldWeights.e w=rawRaisedIndex e k := by
    rw [restrictedPlace_abs_index_tower (K:=K) (M:=L) v,relative,← he]
    exact (Nat.mul_div_assoc e hd).symm
  have prime4 := four_not_dvd_of_odd_prime (GlobalFinitePlaces.rationalPrime_prime v) odd
  have div4 : (4/Nat.gcd 4 k.natAbs)∣4 := ⟨_,(Nat.div_mul_cancel hd).symm⟩
  have htame : ¬prime v∣NumberFieldWeights.e w := by
    intro h
    rw [abs,rawRaisedIndex,Nat.mul_div_assoc _ hd] at h
    exact ((GlobalFinitePlaces.rationalPrime_prime v).dvd_mul.mp h).elim A.tame
      (fun h' => prime4 (h'.trans div4))
  let B : IndexedField v (rawRaisedIndex e k) := {
    E := restrictedCompletionImage (K:=L) v
    finite := restrictedCompletionImage_finite (K:=L) v
    positive := abs ▸ NumberFieldWeights.e_pos w
    tame := abs ▸ htame
    values := fun r => abs ▸ restrictedCompletionImage_valueGroup (K:=L) v r }
  refine ⟨B,?_,?_,?_⟩
  · change A.E≤restrictedCompletionImage (K:=L) v
    rw [hA]
    exact restrictedCompletionImage_tower_le (K:=K) (M:=L) v
  · change inducingEmbedding v t ∈ restrictedCompletionImage (K:=L) v
    rw [← ba]
    exact mem_restrictedCompletionImage v b
  · refine ⟨L,?_,abs.symm,rfl⟩
    have ht : t∈L := b.property
    change 2*(t^2+1)/(t+1)^2∈L
    have htwo : (2:F)∈L := by simpa only [Nat.cast_ofNat] using L.natCast_mem 2
    simpa only [pow_two] using L.div_mem
      (L.mul_mem htwo (L.add_mem (L.mul_mem ht ht) L.one_mem))
      (L.mul_mem (L.add_mem ht L.one_mem) (L.add_mem ht L.one_mem))

end
end StrongRudin.FixedPivot.OddLeafRamification

#print axioms StrongRudin.FixedPivot.OddLeafRamification.fourthStep_with_globalProvenance
