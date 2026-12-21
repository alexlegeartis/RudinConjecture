import StrongRudin.FixedPivotFontaineSource

namespace StrongRudin.FixedPivot.FontaineSource
open Real FontaineBridge SpectralPaper NumberFieldWindow StrongRudin.Archimedean
open scoped NumberField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
local instance factPrimeAtIntegralLaws (v : V F) : Fact (NumberFieldWeights.p v).Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
variable {v : V F} {A : Type*} [CommRing A] {P : IntegralPresentation v A}
variable (S : AtBaseSlot P)

/-- The extra integral facts used for root-change and the affine
polynomial rule. These are properties of the actual bracket and
theta on A_inf, not spectral/height inputs. -/
structure IntegralLocalLaws (P : IntegralPresentation v A) : Prop where
  thetaIntegral : ∀ a : A, ‖P.theta a‖≤1
  kernelIntegral : RingHom.ker P.theta = Ideal.span {P.xi}
  sameValueDivides : ∀ {x : CpAt v}, x≠0 → ∀ r s : RootSystem v x, P.bracket s ∣ P.bracket r

theorem AtBaseSlot.affine_of_integral_laws (L : IntegralLocalLaws P)
    {t : F} {δ ε : CpAt v} (d : S.IsFirst t δ) (e : S.IsFirst (1-t) ε) :
    ‖δ+ε‖≤1 := by
  obtain ⟨r,u,du,eu⟩ := d
  obtain ⟨s,w,ew,fw⟩ := e
  have K : P.bracket r+P.bracket s-1 ∈ RingHom.ker P.theta := by
    rw [RingHom.mem_ker,map_sub,map_add,P.bracket_eval,P.bracket_eval,map_one,map_sub,map_one]
    ring
  rw [L.kernelIntegral,Ideal.mem_span_singleton] at K
  obtain ⟨a,E⟩ := K
  have Aerr := congrArg P.toH E
  rw [map_sub,map_add,map_one,map_mul] at Aerr
  have lifts : S.lift t+S.lift (1-t)=1 := by rw [map_sub,map_one]; ring
  have Z : P.toH P.xi*(u+w)=P.toH P.xi*(-P.toH a) := by
    calc
      _ = S.lift t+S.lift (1-t)-(P.toH (P.bracket r)+P.toH (P.bracket s)) := by
        rw [eu,fw]
        ring
      _ = - (P.toH (P.bracket r)+P.toH (P.bracket s)-1) := by rw [lifts]; ring
      _ = _ := by rw [Aerr]; ring
  have H := P.thetaH_of_xi_mul_eq S.regular Z
  rw [map_add,du,ew,map_neg,P.thetaH_toH] at H
  rw [H,norm_neg]
  exact L.thetaIntegral a

theorem AtBaseSlot.change_of_integral_laws (L : IntegralLocalLaws P)
    {t : F} {δ ε : CpAt v} (tn : t≠0) (d : S.IsFirst t δ) (e : S.IsFirst t ε) :
    ‖δ/ActualCompletion.inducingEmbedding v t-ε/ActualCompletion.inducingEmbedding v t‖≤1 := by
  obtain ⟨r,u,du,eu⟩ := d
  obtain ⟨s,w,ew,fw⟩ := e
  let z := ActualCompletion.inducingEmbedding v t
  have nz : z≠0 := (map_ne_zero _).mpr tn
  obtain ⟨g,G⟩ := L.sameValueDivides nz r s
  have Z : P.theta g=1 := by
    have H := congrArg P.theta G
    rw [P.bracket_eval,map_mul,P.bracket_eval] at H
    exact mul_left_cancel₀ nz (H.symm.trans (mul_one z).symm)
  have K : g-1 ∈ RingHom.ker P.theta := by
    rw [RingHom.mem_ker,map_sub,map_one,Z,sub_self]
  rw [L.kernelIntegral,Ideal.mem_span_singleton] at K
  obtain ⟨a,Aeq⟩ := K
  have E : P.bracket r - P.bracket s = P.xi * (P.bracket s*a) := by
    rw [G,← mul_sub_one,Aeq]
    ring
  have H := congrArg P.toH E
  rw [map_sub,map_mul,map_mul] at H
  have Lw : P.toH P.xi*(u-w)=P.toH P.xi*(-(P.toH (P.bracket s)*P.toH a)) := by
    calc
      _ = (S.lift t-P.toH (P.bracket r))-(S.lift t-P.toH (P.bracket s)) := by
        nth_rw 1 [eu]
        rw [fw]
        ring
      _ = -(P.toH (P.bracket r)-P.toH (P.bracket s)) := by ring
      _ = _ := by rw [H]; ring
  have V₀ := P.thetaH_of_xi_mul_eq S.regular Lw
  rw [map_sub,du,ew,map_neg,map_mul,P.thetaH_toH,P.thetaH_toH,P.bracket_eval] at V₀
  change δ-ε=-(z*P.theta a) at V₀
  change ‖δ/z-ε/z‖≤1
  rw [← sub_div,V₀]
  have C : -(z*P.theta a)/z=-(P.theta a) := by field_simp [nz]
  rw [C,norm_neg]
  exact L.thetaIntegral a

/-- Only the tamely ramified derivative estimate is needed from Beal
4.1 once the elementary integral A_inf facts are available. -/
theorem AtBaseSlot.beal_of_tame (L : IntegralLocalLaws P) {Tame : F → ℕ → Prop}
    (T : ∀ t (e : ℕ) (δ : CpAt v),
      t≠0 → ‖ActualCompletion.inducingEmbedding v t‖≤1 → 0<e → Tame t e →
      S.IsFirst t δ →
      (((-log ‖ActualCompletion.inducingEmbedding v t‖)-log (NumberFieldWeights.p v:ℝ):ℝ):WithTop ℝ)
        ≤ ActualPadicChart.ν (NumberFieldWeights.p v) δ ∧
      ((((e:ℝ)⁻¹-1)*log (NumberFieldWeights.p v:ℝ):ℝ):WithTop ℝ)
        ≤ ActualPadicChart.ν (NumberFieldWeights.p v) δ) :
    Beal41 S Tame :=
  ⟨T,fun _ _ _ _ _ h₁ h₂ => S.affine_of_integral_laws L h₁ h₂,
    fun _ _ _ nt _ h₁ h₂ => S.change_of_integral_laws L nt h₁ h₂⟩

private theorem IntegralPresentation.bracket_transport {x y : CpAt v}
    (h : x=y) (r : RootSystem v x) : P.bracket (h ▸ r)=P.bracket r := by
  cases h
  rfl

/-- Sign/unit check of the actual generator: for the bracket used to
define ξ, the first coefficient of the scalar p is exactly +1. -/
theorem AtBaseSlot.first_p_one :
    S.IsFirst (NumberFieldWeights.p v:F) 1 := by
  have E : (NumberFieldWeights.p v:CpAt v)=
      ActualCompletion.inducingEmbedding v (NumberFieldWeights.p v:F) :=
    (map_natCast _ _).symm
  let r : RootSystem v (ActualCompletion.inducingEmbedding v (NumberFieldWeights.p v:F)) :=
    E ▸ P.pRoots
  refine ⟨r,1,map_one _,?_⟩
  have B : P.bracket r=P.bracket P.pRoots := P.bracket_transport E P.pRoots
  rw [B,mul_one,map_natCast,IntegralPresentation.xi,map_sub,map_natCast]
  ring

end
end StrongRudin.FixedPivot.FontaineSource

#print axioms StrongRudin.FixedPivot.FontaineSource.AtBaseSlot.beal_of_tame
#print axioms StrongRudin.FixedPivot.FontaineSource.AtBaseSlot.first_p_one
