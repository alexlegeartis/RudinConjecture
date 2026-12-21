import StrongRudin.DyadicUniformizerExponents
import StrongRudin.FixedPivotInducingEmbedding

namespace StrongRudin.Numeric.Concrete
open StrongRudin.FixedPivot IsDedekindDomain WithZero Real
open scoped NumberField IntermediateField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
  [Algebra K F] [IsScalarTower ℚ K F]
variable (v : HeightOneSpectrum (𝓞 K)) (w : NumberField.FinitePlace F)
  [w.maximalIdeal.asIdeal.LiesOver v.asIdeal]

attribute [local instance] baseAlgebra

local instance dyadicCpPrime (w : NumberField.FinitePlace F) :
    Fact (ActualCompletion.prime w).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime w⟩

local notation "L₀" => Bottom v
local notation "L" => Ambient w.maximalIdeal
local notation "C" => ActualCompletion.pC w
local notation "r" => ram v w.maximalIdeal

/-- Each subfield map factors through the same genuinely selected ambient
completion. No second choice of a p-adic closure embedding is made. -/
def bottomToCp : L₀ →+* C :=
  (ActualCompletion.completionToCp w).toRingHom.comp (algebraMap L₀ L)

def selectedToCp (t₁ t₂ : L) : Selected (v:=v) t₁ t₂ →+* C :=
  (ActualCompletion.completionToCp w).toRingHom.comp (Selected (v:=v) t₁ t₂).subtype

def unramifiedToCp (t₁ t₂ : L) (b : Selected (v:=v) t₁ t₂) :
    L₀⟮b⟯ →+* C :=
  (selectedToCp v w t₁ t₂).comp L₀⟮b⟯.subtype

omit [IsScalarTower ℚ K F] in
theorem selectedToCp_restrict_bottom (t₁ t₂ : L) (a : L₀) :
    selectedToCp v w t₁ t₂ (algebraMap L₀ (Selected (v:=v) t₁ t₂) a) =
      bottomToCp v w a := rfl

omit [IsScalarTower ℚ K F] in
theorem selectedToCp_matches_global (t₁ t₂ : L)
    (b : Selected (v:=v) t₁ t₂) (x : F)
    (h : algebraMap (Selected (v:=v) t₁ t₂) L b = algebraMap F L x) :
    selectedToCp v w t₁ t₂ b = ActualCompletion.inducingEmbedding w x := by
  change ActualCompletion.completionToCp w
    (algebraMap (Selected (v:=v) t₁ t₂) L b) = _
  rw [h,ActualCompletion.completionToCp_algebraMap]

omit [IsScalarTower ℚ K F] in
theorem selectedToCp_norm_le_one_iff (t₁ t₂ : L) (b : Selected (v:=v) t₁ t₂) :
    ‖selectedToCp v w t₁ t₂ b‖ ≤ 1 ↔ selectedV (v:=v) t₁ t₂ b ≤ 1 :=
  ActualCompletion.completionToCp_norm_le_one_iff w (b:L)

/-- The bottom raw order of 2 is 4; the actual completed inclusion
multiplies it by the genuine relative ramification r. Comparing with
the rational-prime calibration identifies the ambient index as 4r. -/
theorem dyadic_ambient_absIndex
    (hp : ActualCompletion.prime w = 2)
    (hbase : (bottomV (v:=v)) 2 = WithZero.exp (-4:ℤ)) :
    NumberFieldWeights.e w = 4*r := by
  have hW : (ambientV (w:=w.maximalIdeal)) 2 = (WithZero.exp (-4:ℤ))^r := by
    have h := chosen_completedMap_valuation v w.maximalIdeal (2:L₀)
    change (ambientV (w:=w.maximalIdeal))
      (ActualCompletion.completedMap v w.maximalIdeal (2:L₀)) = (bottomV (v:=v) 2)^r at h
    simpa only [map_ofNat,hbase] using h
  have hrp := ActualPadicChart.raw_at_rational_prime (ActualCompletion.prime w) w rfl
  rw [hp] at hrp
  have hcast : (ambientV (w:=w.maximalIdeal)) (2:L) =
      w.maximalIdeal.valuation F (2:F) := by
    have hc := HeightOneSpectrum.adicCompletion.valued_coe F w.maximalIdeal (2:F)
    change (ambientV (w:=w.maximalIdeal)) (algebraMap F L (2:F)) = _ at hc
    simpa only [map_ofNat] using hc
  unfold rawExponent at hrp
  norm_num only [Nat.cast_ofNat] at hrp
  rw [← hcast,hW,WithZero.log_pow,WithZero.log_exp,Int.nsmul_eq_mul] at hrp
  have h : (NumberFieldWeights.e w:ℤ) = 4*(r:ℤ) := by linarith only [hrp]
  exact_mod_cast h

/-- Normalize the chosen ambient field in Cp in units of log 2. -/
theorem ambientToCp_neglog (hp : ActualCompletion.prime w = 2)
    (hbase : (bottomV (v:=v)) 2 = WithZero.exp (-4:ℤ)) {x : L} (hx : x ≠ 0) :
    -log ‖ActualCompletion.completionToCp w x‖ =
      -(((ambientV (w:=w.maximalIdeal) x).log:ℤ) : ℝ) /
        (4*(r:ℝ)) * log 2 := by
  rw [ActualCompletion.completionToCp_log w hx,dyadic_ambient_absIndex v w hp hbase,hp]
  change -(-(rawExponent (ambientV (w:=w.maximalIdeal)) x:ℝ) /
      ((4*r:ℕ):ℝ) * log 2) = _
  simp only [rawExponent,Int.cast_neg,Nat.cast_mul,Nat.cast_ofNat]
  ring

/-- The selected branch uses the ambient raw valuation, not a fresh
valuation on an isomorphic copy of the small field. -/
theorem selectedToCp_neglog (hp : ActualCompletion.prime w = 2)
    (hbase : (bottomV (v:=v)) 2 = WithZero.exp (-4:ℤ))
    (t₁ t₂ : L) {x : Selected (v:=v) t₁ t₂} (hx : x ≠ 0) :
    -log ‖selectedToCp v w t₁ t₂ x‖ =
      -(((selectedV (v:=v) t₁ t₂ x).log:ℤ):ℝ) / (4*(r:ℝ)) * log 2 := by
  exact ambientToCp_neglog v w hp hbase
    ((map_ne_zero (algebraMap (Selected (v:=v) t₁ t₂) L)).mpr hx)

/-- On the bottom field the r factor cancels exactly. -/
theorem bottomToCp_neglog (hp : ActualCompletion.prime w = 2)
    (hbase : (bottomV (v:=v)) 2 = WithZero.exp (-4:ℤ))
    {x : L₀} (hx : x ≠ 0) :
    -log ‖bottomToCp v w x‖ = -(((bottomV (v:=v) x).log:ℤ):ℝ)/4*log 2 := by
  change -log ‖ActualCompletion.completionToCp w (algebraMap L₀ L x)‖ = _
  rw [ambientToCp_neglog v w hp hbase ((map_ne_zero (algebraMap L₀ L)).mpr hx)]
  change -(((ambientV (w:=w.maximalIdeal)
      (ActualCompletion.completedMap v w.maximalIdeal x)).log:ℤ):ℝ)/(4*(r:ℝ))*log 2 = _
  rw [show ambientV (w:=w.maximalIdeal)
    (ActualCompletion.completedMap v w.maximalIdeal x) = (bottomV (v:=v) x)^r
      from chosen_completedMap_valuation v w.maximalIdeal x,
    WithZero.log_pow,Int.nsmul_eq_mul,Int.cast_mul,Int.cast_natCast]
  have hr : (r:ℝ) ≠ 0 := by exact_mod_cast ram_ne_zero v w.maximalIdeal
  field_simp

/-- The concrete scale law of the chosen unramified intermediate
cancels the identical ambient r, in the same Cp. -/
theorem unramifiedToCp_neglog (hp : ActualCompletion.prime w = 2)
    (hbase : (bottomV (v:=v)) 2 = WithZero.exp (-4:ℤ))
    (t₁ t₂ : L) (b : Selected (v:=v) t₁ t₂)
    (VU : Valuation L₀⟮b⟯ ℤᵐ⁰)
    (scale : ∀ a : L₀⟮b⟯,
      (selectedV (v:=v) t₁ t₂ (algebraMap L₀⟮b⟯ (Selected (v:=v) t₁ t₂) a)).log =
        (VU a).log*r)
    {x : L₀⟮b⟯} (hx : x ≠ 0) :
    -log ‖unramifiedToCp v w t₁ t₂ b x‖ = -((VU x).log:ℝ)/4*log 2 := by
  change -log ‖selectedToCp v w t₁ t₂
    (algebraMap L₀⟮b⟯ (Selected (v:=v) t₁ t₂) x)‖ = _
  rw [selectedToCp_neglog v w hp hbase t₁ t₂
    ((map_ne_zero (algebraMap L₀⟮b⟯ (Selected (v:=v) t₁ t₂))).mpr hx),
    scale,Int.cast_mul,Int.cast_natCast]
  have hr : (r:ℝ) ≠ 0 := by exact_mod_cast ram_ne_zero v w.maximalIdeal
  field_simp

/-- The actual selected uniformizer has normalized dyadic order
1/(4e) under the same embedding as the original chart. -/
theorem selectedToCp_uniformizer_neglog (hp : ActualCompletion.prime w = 2)
    (hbase : (bottomV (v:=v)) 2 = WithZero.exp (-4:ℤ))
    (t₁ t₂ : L) (uπ : Selected (v:=v) t₁ t₂) {e : ℕ} (he : 0 < e)
    (huπ : (selectedV (v:=v) t₁ t₂ uπ).log*e = -(r:ℤ)) :
    -log ‖selectedToCp v w t₁ t₂ uπ‖ = (1/(4*(e:ℝ))) * log 2 := by
  have hr : 0 < r := Nat.pos_of_ne_zero (ram_ne_zero v w.maximalIdeal)
  have hp0 : uπ ≠ 0 := by
    intro h
    rw [h,map_zero,WithZero.log_zero,zero_mul] at huπ
    exact (Int.neg_ne_zero.mpr (by exact_mod_cast hr.ne')) huπ.symm
  rw [selectedToCp_neglog v w hp hbase t₁ t₂ hp0,
    dyadic_uniformizer_normalized_exponent hr he huπ]

end
end StrongRudin.Numeric.Concrete

#print axioms StrongRudin.Numeric.Concrete.selectedToCp_matches_global
#print axioms StrongRudin.Numeric.Concrete.dyadic_ambient_absIndex
#print axioms StrongRudin.Numeric.Concrete.bottomToCp_neglog
#print axioms StrongRudin.Numeric.Concrete.unramifiedToCp_neglog
#print axioms StrongRudin.Numeric.Concrete.selectedToCp_uniformizer_neglog
