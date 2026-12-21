import StrongRudin.DyadicSelectedLocalField
import StrongRudin.DyadicCompletionResidue
import StrongRudin.DyadicRestrictedValuation
import StrongRudin.DyadicResidueLift

namespace StrongRudin.Numeric
open StrongRudin.FixedPivot Polynomial IsDedekindDomain IsLocalRing WithZero
open scoped NumberField IntermediateField
noncomputable section

/-- The actual local lifting conclusion on the two restricted valuation rings.
The residue map is induced by the supplied compatible field inclusion. -/
def SelectedResidueConclusion
    {K E : Type*} [Field K] [Field E] (V : Valuation K ℤᵐ⁰) (W : Valuation E ℤᵐ⁰)
    (j : K →+* E) (e : ℕ) (he : e ≠ 0) (hv : ∀ x, W (j x)=V x^e) : Prop :=
  let A := V.valuationSubring
  let B := W.valuationSubring
  let i := integerLocalMap V W j e hv
  let _ : Algebra A B := i.toAlgebra
  let _ : IsLocalHom (algebraMap A B) := integerLocalMap_isLocal V W j e he hv
  ∃ (P : A[X]) (b : B), P.Monic ∧
    P.map (residue A) = minpoly (ResidueField A) (residue B b) ∧
    (ResidueField A)⟮residue B b⟯ = ⊤ ∧ aeval b P = 0 ∧
    IsUnit (aeval b P.derivative)

private theorem selectedResidue_of_henselian
    {K E : Type*} [Field K] [Field E] (V : Valuation K ℤᵐ⁰) (W : Valuation E ℤᵐ⁰)
    (j : K →+* E) (e : ℕ) (he : e ≠ 0) (hv : ∀ x, W (j x)=V x^e)
    [Finite (ResidueField W.valuationSubring)]
    [HenselianRing W.valuationSubring (maximalIdeal W.valuationSubring)] :
    SelectedResidueConclusion V W j e he hv := by
  let i := integerLocalMap V W j e hv
  let : Algebra V.valuationSubring W.valuationSubring := i.toAlgebra
  let : IsLocalHom (algebraMap V.valuationSubring W.valuationSubring) :=
    integerLocalMap_isLocal V W j e he hv
  exact full_residue_generator_lift

namespace Concrete

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
  [Algebra K F] [IsScalarTower ℚ K F]
variable (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 F))
  [w.asIdeal.LiesOver v.asIdeal]

abbrev Bottom := v.adicCompletion K
abbrev Ambient := w.adicCompletion F

@[instance_reducible]
def baseAlgebra : Algebra (Bottom v) (Ambient w) :=
  (ActualCompletion.completedMap (K:=K) (L:=F) v w).toAlgebra

def ram : ℕ := v.asIdeal.ramificationIdx' w.asIdeal

omit [NumberField K] [IsScalarTower ℚ K F] in
theorem ram_ne_zero : ram v w ≠ 0 :=
  Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ v.ne_bot

variable {v w}
attribute [local instance] baseAlgebra

abbrev Selected (t₁ t₂ : Ambient w) := (Bottom v)⟮t₁⟯⟮t₂⟯

def bottomV : Valuation (Bottom v) ℤᵐ⁰ := Valued.v

def ambientV : Valuation (Ambient w) ℤᵐ⁰ := Valued.v

def selectedV (t₁ t₂ : Ambient w) : Valuation (Selected (v:=v) t₁ t₂) ℤᵐ⁰ :=
  (ambientV (w:=w)).comap (Selected (v:=v) t₁ t₂).subtype

theorem selected_valuation_pow (t₁ t₂ : Ambient w) (x : Bottom v) :
    selectedV (v:=v) t₁ t₂ (algebraMap (Bottom v) (Selected (v:=v) t₁ t₂) x)
      = bottomV (v:=v) x ^ ram v w := by
  change (ambientV (w:=w)) (algebraMap (Bottom v) (Ambient w) x) = _
  exact chosen_completedMap_valuation v w x

/-- Supply the actual primitive residue lift on the selected ratio field.
The base calibration is exactly what `dyadicBase_completion_ready`
proves for `ℚ(ζ₈,α)` at any chosen place over two. -/
theorem selectedPrimitiveResidue
    {t₁ t₂ z₂ : Ambient w}
    (hbase : (bottomV (v:=v)) 2 = exp (-4:ℤ))
    (data : DyadicActualRatioTower (K:=Bottom v) t₁ t₂ z₂) :
    SelectedResidueConclusion (bottomV (v:=v)) (selectedV (v:=v) t₁ t₂)
      (algebraMap _ _) (ram v w) (ram_ne_zero v w) (selected_valuation_pow t₁ t₂) := by
  let T := Selected (v:=v) t₁ t₂
  let W := selectedV (v:=v) t₁ t₂
  let WA := ambientV (w:=w)
  let : NontriviallyNormedField (Bottom v) := actualCompletionNontriviallyNormed v
  let : ContinuousSMul (Bottom v) (Ambient w) :=
    ActualCompletion.completedContinuousSMul (K:=K) (L:=F) v w
  let : CompleteSpace T := selected_ratio_field_complete data
  have htwo : W (2:T) = (exp (-4:ℤ))^ram v w := by
    have h := selected_valuation_pow (v:=v) t₁ t₂ (2:Bottom v)
    simpa only [map_ofNat,hbase] using h
  have htwo_lt : W (2:T) < 1 := by
    rw [htwo]
    have h : (exp (-4:ℤ)) < 1 := by rw [← exp_zero]; exact exp_lt_exp.mpr (by decide)
    exact pow_lt_one₀ zero_le h (ram_ne_zero v w)
  have htwo₀ : W (2:T) ≠ 0 := by simp [htwo]
  let : Valued T ℤᵐ⁰ :=
    valued_subfield T.toSubfield (2:T) htwo_lt htwo₀
  obtain ⟨π,hπ,hπ₀,hmax⟩ := largest_subunit_value W ⟨2,htwo_lt,htwo₀⟩
  let : IsAdicComplete (maximalIdeal W.valuationSubring) W.valuationSubring :=
    complete_valued_integers_adicComplete π hπ hπ₀ hmax
  have hToAmbient (y : T) : WA (T.subtype y) = W y^1 := by
    rw [pow_one]
    rfl
  let ia := integerLocalMap W WA T.subtype 1 hToAmbient
  let : IsLocalHom ia := integerLocalMap_isLocal W WA T.subtype 1 (by decide) hToAmbient
  let : Finite (ResidueField WA.valuationSubring) := completion_residue_finite w
  let : Finite (ResidueField W.valuationSubring) :=
    Finite.of_injective (ResidueField.map ia) (RingHom.injective _)
  exact selectedResidue_of_henselian _ _ _ _ (ram_ne_zero v w)
    (selected_valuation_pow t₁ t₂)

end Concrete

#print axioms StrongRudin.Numeric.Concrete.selectedPrimitiveResidue

end
end StrongRudin.Numeric
