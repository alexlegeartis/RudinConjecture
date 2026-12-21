import StrongRudin.DyadicActualUniformizer

namespace StrongRudin.Numeric.Concrete
open StrongRudin.FixedPivot IsDedekindDomain Polynomial IsLocalRing WithZero
open scoped NumberField IntermediateField
noncomputable section

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
  [Algebra K F] [IsScalarTower ℚ K F]
variable {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 F)}
  [w.asIdeal.LiesOver v.asIdeal]

attribute [local instance] baseAlgebra

/-- The full integral/unramified and Eisenstein decomposition of the actual
selected ratio field above the same chosen dyadic completion. This needs
only the known base calibration and the already indexed radical tower. -/
theorem selectedUniformizer
    {t₁ t₂ z₂ : Ambient w}
    (hbase : (bottomV (v:=v)) 2 = exp (-4:ℤ))
    (data : DyadicActualRatioTower (K:=Bottom v) t₁ t₂ z₂) :
    let V := bottomV (v:=v)
    let W := selectedV (v:=v) t₁ t₂
    let A := V.valuationSubring
    let B := W.valuationSubring
    let j := algebraMap (Bottom v) (Selected (v:=v) t₁ t₂)
    let r := ram v w
    let i := integerLocalMap V W j r (selected_valuation_pow t₁ t₂)
    let _ : Algebra A B := i.toAlgebra
    let _ : IsLocalHom (algebraMap A B) := integerLocalMap_isLocal V W j r
      (ram_ne_zero v w) (selected_valuation_pow t₁ t₂)
    ∃ (P : A[X]) (b : B), P.Monic ∧ aeval b P = 0 ∧
      IsUnit (aeval b P.derivative) ∧
      P.map (residue A) = minpoly (ResidueField A) (residue B b) ∧
      (ResidueField A)⟮residue B b⟯ = ⊤ ∧
      Module.finrank (Bottom v) (Bottom v)⟮(b:Selected (v:=v) t₁ t₂)⟯ =
        Module.finrank (ResidueField A) (ResidueField B) ∧
      ActualUniformizerSplice (K:=Bottom v) W b r := by
  let K0 := Bottom v
  let T := Selected (v:=v) t₁ t₂
  let V := bottomV (v:=v)
  let W := selectedV (v:=v) t₁ t₂
  let A := V.valuationSubring
  let B := W.valuationSubring
  let r := ram v w
  have hr := ram_ne_zero v w
  have hscale := selected_valuation_pow (v:=v) t₁ t₂
  let i := integerLocalMap V W (algebraMap K0 T) r hscale
  let : Algebra A B := i.toAlgebra
  let : IsLocalHom (algebraMap A B) :=
    integerLocalMap_isLocal V W (algebraMap K0 T) r hr hscale
  let : IsIntegrallyClosed A := (Valuation.valuationSubring.integers V).isIntegrallyClosed
  let : Algebra A T := ((algebraMap K0 T).comp (algebraMap A K0)).toAlgebra
  let : IsScalarTower A K0 T := IsScalarTower.of_algebraMap_eq fun a => rfl
  let : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq fun a => rfl
  obtain ⟨P,b,mon,root,unit,hmp,hgen,deg,hvalue,-⟩ :=
    selectedResidue_unramified V W r hr hscale (selectedPrimitiveResidue hbase data)
  have hb : IsIntegral K0 (b:T) := by
    apply minpoly.ne_zero_iff.mp
    change minpoly K0 (algebraMap B T b) ≠ 0
    rw [residue_lift_minpoly (K:=K0) (L:=T) P b mon hmp root]
    exact (mon.map _).ne_zero
  have hbbar : IsIntegral (ResidueField A) (residue B b) := by
    apply minpoly.ne_zero_iff.mp
    rw [← hmp]
    exact (mon.map _).ne_zero
  let : NontriviallyNormedField K0 := actualCompletionNontriviallyNormed v
  let : ContinuousSMul K0 (Ambient w) :=
    ActualCompletion.completedContinuousSMul (K:=K) (L:=F) v w
  let : ContinuousSMul K0 T := by
    change ContinuousSMul K0 (T.restrictScalars K0).toSubmodule
    infer_instance
  have htwo : W (2:T) = (exp (-4:ℤ))^r := by
    have h := hscale (2:K0)
    simpa only [map_ofNat,hbase] using h
  have htwo_lt : W (2:T) < 1 := by
    rw [htwo]
    have h : (exp (-4:ℤ)) < 1 := by rw [← exp_zero]; exact exp_lt_exp.mpr (by decide)
    exact pow_lt_one₀ zero_le h hr
  have htwo₀ : W (2:T) ≠ 0 := by simp [htwo]
  let : Valued T ℤᵐ⁰ := valued_subfield T.toSubfield (2:T) htwo_lt htwo₀
  exact ⟨P,b,mon,root,unit,hmp,hgen,deg,
    actual_uniformizer_splice V (v.valuedAdicCompletion_surjective K) r hr hscale b hb
      hvalue ⟨hbbar,hgen⟩⟩

#print axioms StrongRudin.Numeric.Concrete.selectedUniformizer

end
end StrongRudin.Numeric.Concrete
