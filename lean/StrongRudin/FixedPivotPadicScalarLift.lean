import StrongRudin.FixedPivotActualBaseSlot
import Mathlib.RingTheory.WittVector.Compare

namespace StrongRudin.FixedPivot.FontaineSource
open FontaineBridge SpectralPaper MonoidWithZeroHom.ValueGroup₀
open scoped NumberField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
local notation "P[" v "]" => NumberFieldWeights.p v
local notation "O[" v "]" => 𝓞_ℂ_[P[v]]
local instance scalarPrime (v : V F) : Fact P[v].Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local instance scalarNonunit (v : V F) : Fact (¬ IsUnit (P[v] : O[v])) :=
  ⟨cpInt_prime_nonunit P[v]⟩
local instance scalarAdic (v : V F) : IsAdicComplete (Ideal.span {(P[v] : O[v])}) O[v] :=
  cpInt_adicComplete P[v]

private def padicIntCp (v : V F) : ℤ_[P[v]] →+* O[v] :=
  (((algebraMap ℚ_[P[v]] (CpAt v)).comp (algebraMap ℤ_[P[v]] ℚ_[P[v]])).codRestrict
    (PadicComplexInt P[v]).toSubring (fun x => by
      change (PadicComplex.valued P[v]).v (((x:ℤ_[P[v]]):ℚ_[P[v]]):CpAt v) ≤ 1
      have N : ‖(((x:ℤ_[P[v]]):ℚ_[P[v]]):CpAt v)‖≤1 := by
        rw [PadicComplex.norm_extends' P[v]]
        exact PadicInt.norm_le_one x
      rw [PadicComplex.norm_eq_norm P[v],Valuation.norm_def,
        PadicComplex.RankOne.hom_eq_embedding,Valuation.embedding_restrict] at N
      exact_mod_cast N))

/-- The scalar inclusion is the usual `W(𝔽ₚ) = ℤₚ` inside the actual A_inf. -/
def padicIntAInf (v : V F) : ℤ_[P[v]] →+* actualAInf v :=
  (WittVector.map (ZMod.castHom (dvd_refl P[v]) (PreTilt O[v] P[v]))).comp
    (WittVector.fromPadicInt P[v])

theorem padicIntAInf_theta (v : V F) :
    (WittVector.fontaineTheta O[v] P[v]).comp (padicIntAInf v) = padicIntCp v := by
  let f := (WittVector.fontaineTheta O[v] P[v]).comp (padicIntAInf v)
  let g := padicIntCp v
  apply RingHom.ext
  intro x
  apply (IsHausdorff.eq_iff_smodEq (I := Ideal.span {(P[v] : O[v])})).mpr
  intro n
  have H := PadicInt.appr_spec n x
  obtain ⟨z,hz⟩ := Ideal.mem_span_singleton.mp H
  have A (φ : ℤ_[P[v]] →+* O[v]) :
      φ x - (x.appr n:O[v]) ∈ (Ideal.span {(P[v] : O[v])})^n := by
    rw [Ideal.span_singleton_pow]
    apply Ideal.mem_span_singleton.mpr
    refine ⟨φ z,?_⟩
    simpa only [map_sub,map_mul,map_pow,map_natCast] using congrArg φ hz
  rw [SModEq.sub_mem,← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one]
  exact (by
    have E : f x-g x = (f x-(x.appr n:O[v]))-(g x-(x.appr n:O[v])) := by ring
    rw [E]
    exact Ideal.sub_mem _ (A f) (A g))

/-- The integral scalar map to the same first-order quotient. -/
def padicIntH02 (v : V F) : ℤ_[P[v]] →+* (actualIntegralPresentation v).H02 :=
  (actualIntegralPresentation v).toH.comp (padicIntAInf v)

theorem padicIntH02_theta (v : V F) (x : ℤ_[P[v]]) :
    (actualIntegralPresentation v).thetaH (padicIntH02 v x) =
      algebraMap ℚ_[P[v]] (CpAt v) (algebraMap ℤ_[P[v]] ℚ_[P[v]] x) := by
  rw [padicIntH02,RingHom.comp_apply,IntegralPresentation.thetaH_toH]
  change (↑(WittVector.fontaineTheta O[v] P[v] (padicIntAInf v x)):CpAt v) = _
  have H := DFunLike.congr_fun (padicIntAInf_theta v) x
  change WittVector.fontaineTheta O[v] P[v] (padicIntAInf v x)=padicIntCp v x at H
  rw [H]
  rfl

/-- Extend the scalar lift by inverting the nonzero p-adic integers. -/
def padicScalarLift (v : V F) : ℚ_[P[v]] →+* (actualIntegralPresentation v).H02 :=
  IsLocalization.lift (M := nonZeroDivisors ℤ_[P[v]]) (S := ℚ_[P[v]])
    (g := padicIntH02 v)
    (fun a => StrongRudin.isUnit_of_nonzero_of_squareZero _
      (actualThetaH_surjective v) (@actualThetaH_squareZero F _ _ v)
      (by
        rw [padicIntH02_theta]
        simpa only [map_zero] using (algebraMap ℚ_[P[v]] (CpAt v)).injective.ne
          ((IsFractionRing.injective ℤ_[P[v]] ℚ_[P[v]]).ne (mem_nonZeroDivisors_iff_ne_zero.mp a.property))))

theorem padicScalarLift_theta (v : V F) :
    (actualIntegralPresentation v).thetaH.comp (padicScalarLift v) =
      algebraMap ℚ_[P[v]] (CpAt v) := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors ℤ_[P[v]])
  apply RingHom.ext
  intro x
  rw [RingHom.comp_apply,RingHom.comp_apply,RingHom.comp_apply,padicScalarLift,
    IsLocalization.lift_eq,padicIntH02_theta]


/-- Local algebraic extensions use the same scalar lift into the
same quotient; no independently chosen first-order derivative. -/
theorem exists_padicFieldLift (v : V F) {E : Type*} [Field E]
    [Algebra ℚ_[P[v]] E] [FiniteDimensional ℚ_[P[v]] E]
    (f : E →+* CpAt v)
    (hf : f.comp (algebraMap ℚ_[P[v]] E)=algebraMap ℚ_[P[v]] (CpAt v)) :
    ∃ h : E →+* (actualIntegralPresentation v).H02,
      (actualIntegralPresentation v).thetaH.comp h = f ∧
      h.comp (algebraMap ℚ_[P[v]] E)=padicScalarLift v :=
  StrongRudin.exists_finiteSeparable_lift _
    (actualThetaH_surjective v) (@actualThetaH_squareZero F _ _ v) f
    (padicScalarLift v) ((padicScalarLift_theta v).trans hf.symm)

end
end StrongRudin.FixedPivot.FontaineSource

#print axioms StrongRudin.FixedPivot.FontaineSource.padicIntAInf_theta
#print axioms StrongRudin.FixedPivot.FontaineSource.padicScalarLift_theta

#print axioms StrongRudin.FixedPivot.FontaineSource.exists_padicFieldLift
