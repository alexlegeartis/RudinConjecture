import StrongRudin.FixedPivotPadicCompatibility
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace StrongRudin.FixedPivot
open IsDedekindDomain WithZero Filter
open scoped NumberField
noncomputable section

namespace ActualCompletion

open MonoidWithZeroHom.ValueGroup₀

private theorem continuous_withVal_pow {K L : Type*} [Field K] [Field L]
    (v : Valuation K ℤᵐ⁰) (w : Valuation L ℤᵐ⁰)
    (surj : Function.Surjective v) (f : K →+* L) {e : ℕ}
    (ep : 1 ≤ e) (hv : ∀ x : K, w (f x) = v x ^ e) :
    Continuous (WithVal.map v w f) := by
  apply continuous_of_continuousAt_zero (WithVal.map v w f)
  rw [ContinuousAt, map_zero,
    (Valued.hasBasis_nhds_zero (WithVal v) ℤᵐ⁰).tendsto_iff
      (Valued.hasBasis_nhds_zero (WithVal w) ℤᵐ⁰)]
  intro γ _
  let r := embedding (γ.val)
  have rnz : r ≠ 0 := by
    intro hr
    exact γ.ne_zero (embedding_strictMono.injective (hr.trans (map_zero embedding).symm))
  have rm : min r 1 ≠ 0 := ne_of_gt (lt_min (zero_lt_iff.mpr rnz) zero_lt_one)
  obtain ⟨z,hz⟩ := surj (min r 1)
  let a := WithVal.toVal v z
  have hz' : (Valued.v : Valuation (WithVal v) ℤᵐ⁰) a ≠ 0 := by
    change v z ≠ 0
    exact hz.symm ▸ rm
  let ga := Units.mk0 ((Valued.v : Valuation (WithVal v) ℤᵐ⁰).restrict a)
    (fun h => hz' ((Valuation.restrict_eq_zero_iff _).mp h))
  refine ⟨ga,trivial,?_⟩
  intro x hx
  have H := (Valuation.restrict_lt_iff_lt_embedding _).mp hx
  change (Valued.v : Valuation (WithVal v) ℤᵐ⁰) x <
      embedding ((Valued.v : Valuation (WithVal v) ℤᵐ⁰).restrict a) at H
  rw [Valuation.embedding_restrict] at H
  change v x.ofVal < v z at H
  rw [hz] at H
  apply (Valuation.restrict_lt_iff_lt_embedding _).mpr
  change w (f x.ofVal) < r
  rw [hv]
  have step : v x.ofVal ^ e ≤ v x.ofVal := by
    simpa only [pow_one] using
      pow_le_pow_right_of_le_one' (H.le.trans (min_le_right r 1)) ep
  exact step.trans_lt (H.trans_le (min_le_left r 1))

section Tower

variable {A B K L : Type*} [CommRing A] [CommRing B] [IsDedekindDomain A]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B]
  [Field K] [Field L] [Algebra K L] [Algebra A K] [IsFractionRing A K]
  [Algebra A L] [IsScalarTower A K L]
  [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]

variable (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
  [w.asIdeal.LiesOver v.asIdeal]

theorem continuous_withVal_algebraMap :
    Continuous (WithVal.map (v.valuation K) (w.valuation L) (algebraMap K L)) := by
  let _ := w.isPrime
  have he : 1 ≤ v.asIdeal.ramificationIdx' w.asIdeal :=
    Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ v.ne_bot)
  exact continuous_withVal_pow (v.valuation K) (w.valuation L)
    (v.valuation_surjective K) (algebraMap K L) he
    (fun x => (HeightOneSpectrum.valuation_liesOver L v w x).symm)

open UniformSpace in
/-- The completed inclusion of the actual height-one places of a
number-field tower. Continuity is proved from the actual relative
ramification exponent, not imposed as an embedding hypothesis. -/
def completedMap : v.adicCompletion K →+* w.adicCompletion L :=
  ((HeightOneSpectrum.adicCompletion.equiv L w).symm.toRingHom.comp
    (Completion.mapRingHom
      (WithVal.map (v.valuation K) (w.valuation L) (algebraMap K L))
      (continuous_withVal_algebraMap v w))).comp
        (HeightOneSpectrum.adicCompletion.equiv K v).toRingHom

theorem completedMap_continuous : Continuous (completedMap (K := K) (L := L) v w) :=
  (HeightOneSpectrum.adicCompletion.continuous_ofCompletion L w).comp
    (UniformSpace.Completion.continuous_map.comp
      (HeightOneSpectrum.adicCompletion.continuous_toCompletion K v))

theorem completedMap_algebraMap (x : K) :
    completedMap v w (algebraMap K (v.adicCompletion K) x) =
      algebraMap L (w.adicCompletion L) (algebraMap K L x) := by
  apply HeightOneSpectrum.adicCompletion.ext
  change (UniformSpace.Completion.mapRingHom
    (WithVal.map (v.valuation K) (w.valuation L) (algebraMap K L))
      (continuous_withVal_algebraMap v w))
    ((WithVal.toVal (v.valuation K) x):(v.valuation K).Completion) =
      ((WithVal.toVal (w.valuation L) (algebraMap K L x)):(w.valuation L).Completion)
  rw [UniformSpace.Completion.mapRingHom_coe]
  rfl

scoped instance completedAlgebra : Algebra (v.adicCompletion K) (w.adicCompletion L) :=
  (completedMap v w).toAlgebra

scoped instance completedIsScalarTower :
    IsScalarTower K (v.adicCompletion K) (w.adicCompletion L) :=
  IsScalarTower.of_algebraMap_eq fun x => (completedMap_algebraMap v w x).symm

scoped instance completedContinuousSMul :
    ContinuousSMul (v.adicCompletion K) (w.adicCompletion L) where
  continuous_smul := by
    simp_rw [Algebra.smul_def,RingHom.algebraMap_toAlgebra]
    exact ((completedMap_continuous (K := K) (L := L) v w).comp continuous_fst).mul continuous_snd

end Tower

end ActualCompletion
end
end StrongRudin.FixedPivot

#print axioms StrongRudin.FixedPivot.ActualCompletion.completedMap_continuous
#print axioms StrongRudin.FixedPivot.ActualCompletion.completedMap_algebraMap
