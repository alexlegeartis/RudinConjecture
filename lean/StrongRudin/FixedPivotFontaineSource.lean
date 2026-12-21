import StrongRudin.FixedPivotSpectralReady
import StrongRudin.FixedPivotCanonicalSupport
import Mathlib.RingTheory.Localization.Away.Basic

namespace StrongRudin.FixedPivot.FontaineSource
open Real FontaineBridge SpectralPaper NumberFieldWindow StrongRudin.Archimedean
open scoped NumberField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
local instance factPrime (v : V F) : Fact (NumberFieldWeights.p v).Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

/-- An integral compatible root system inducing exactly the indicated
element of the actual Mathlib C_p. Source brackets are the Teichmüller
lifts of the reductions of these sequences to the tilt. -/
structure RootSystem (v : V F) (x : CpAt v) where
  root : ℕ → CpAt v
  zero : root 0=x
  step : ∀ i, (root (i+1))^(NumberFieldWeights.p v)=root i
  integral : ∀ i, ‖root i‖≤1

private def nextRoot (v : V F) (x : CpAt v) : CpAt v :=
  Classical.choose (IsAlgClosed.exists_pow_nat_eq x (GlobalFinitePlaces.rationalPrime_prime v).pos)

private theorem nextRoot_pow (v : V F) (x : CpAt v) :
    (nextRoot v x)^(NumberFieldWeights.p v)=x :=
  Classical.choose_spec (IsAlgClosed.exists_pow_nat_eq x (GlobalFinitePlaces.rationalPrime_prime v).pos)

private def roots (v : V F) (x : CpAt v) : ℕ → CpAt v
  | 0 => x
  | n+1 => nextRoot v (roots v x n)

/-- Root existence uses the actual C_p rather than a new source axiom. -/
def rootSystem (v : V F) (x : CpAt v) (hx : ‖x‖≤1) : RootSystem v x where
  root := roots v x
  zero := rfl
  step := fun i => nextRoot_pow v (roots v x i)
  integral := by
    intro i
    induction i with
    | zero => exact hx
    | succ i ih =>
      apply (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one
        (GlobalFinitePlaces.rationalPrime_prime v).ne_zero).mp
      rw [← norm_pow,one_pow]
      exact (congrArg norm (nextRoot_pow v (roots v x i))).trans_le ih

/-- The portion of the genuine integral A_inf presentation used at
the base slot. A is the source Witt ring of the tilt, theta is
Fontaine's map composed with O_Cp → C_p, and bracket is the
Teichmüller lift of the indicated root system. Their construction as
the genuine period-ring maps is external; the laws used are below. -/
structure IntegralPresentation (v : V F) (A : Type*) [CommRing A] where
  theta : A →+* CpAt v
  bracket : {x : CpAt v} → RootSystem v x → A
  bracket_eval : ∀ {x : CpAt v} (r : RootSystem v x), theta (bracket r)=x
  pRoots : RootSystem v (NumberFieldWeights.p v : CpAt v)

variable {v : V F} {A : Type*} [CommRing A] (P : IntegralPresentation v A)

/-- Fix the same bracket of p, and hence the same ξ, for all arguments
at this actual finite place. -/
def IntegralPresentation.xi : A :=
  (NumberFieldWeights.p v : A) - P.bracket P.pRoots

theorem IntegralPresentation.theta_xi : P.theta P.xi=0 := by
  simp [IntegralPresentation.xi,P.bracket_eval]

abbrev IntegralPresentation.Inverted (_P : IntegralPresentation v A) :=
  Localization.Away (NumberFieldWeights.p v : A)

def IntegralPresentation.thetaInv : P.Inverted →+* CpAt v :=
  IsLocalization.Away.lift (NumberFieldWeights.p v : A)
    (g := P.theta) (by
      rw [map_natCast]
      exact isUnit_iff_ne_zero.mpr (by exact_mod_cast (GlobalFinitePlaces.rationalPrime_prime v).ne_zero))

theorem IntegralPresentation.thetaInv_map (a : A) :
    P.thetaInv (algebraMap A P.Inverted a)=P.theta a :=
  IsLocalization.Away.lift_eq _ _ _

def IntegralPresentation.xiInv : P.Inverted :=
  algebraMap A P.Inverted P.xi

theorem IntegralPresentation.thetaInv_xi : P.thetaInv P.xiInv=0 :=
  (P.thetaInv_map _).trans P.theta_xi

def IntegralPresentation.ideal2 : Ideal P.Inverted :=
  Ideal.span {P.xiInv^2}

abbrev IntegralPresentation.H02 := P.Inverted ⧸ P.ideal2

def IntegralPresentation.toH : A →+* P.H02 :=
  (Ideal.Quotient.mk P.ideal2).comp (algebraMap A P.Inverted)

def IntegralPresentation.thetaH : P.H02 →+* CpAt v :=
  Ideal.Quotient.lift P.ideal2 P.thetaInv (by
    intro a ha
    have H : P.ideal2 ≤ RingHom.ker P.thetaInv := by
      apply Ideal.span_le.mpr
      intro b hb
      have E : b=P.xiInv^2 := hb
      change P.thetaInv b=0
      rw [E,map_pow,P.thetaInv_xi]
      norm_num
    exact H ha)

theorem IntegralPresentation.thetaH_mk (w : P.Inverted) :
    P.thetaH (Ideal.Quotient.mk P.ideal2 w)=P.thetaInv w :=
  Ideal.Quotient.lift_mk _ _ _

theorem IntegralPresentation.thetaH_toH (w : A) :
    P.thetaH (P.toH w)=P.theta w :=
  (P.thetaH_mk _).trans (P.thetaInv_map w)

theorem IntegralPresentation.xi_sq_zero : (P.toH P.xi)^2=0 := by
  rw [← map_pow]
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  rw [map_pow]
  exact Ideal.subset_span rfl

/-- The narrow base-slot facts from the source: the inverted θ kernel
is (ξ), and the algebraic lift is the one reducing to the existing
actual inducing embedding. Algebraic lifts of global F elements are
the restrictions of the source's algebraic Q_p-closure lift. -/
structure AtBaseSlot where
  lift : F →+* P.H02
  reduces : P.thetaH.comp lift = ActualCompletion.inducingEmbedding v
  kernel : RingHom.ker P.thetaInv = Ideal.span {P.xiInv}
  regular : Function.Injective (P.xiInv * ·)

variable {P} (S : AtBaseSlot P)

theorem AtBaseSlot.reduces_apply (t : F) :
    P.thetaH (S.lift t)=ActualCompletion.inducingEmbedding v t :=
  DFunLike.congr_fun S.reduces t

/-- Literal coefficient equation in the square-zero thickening.
The coefficient is θ of a quotient by the *fixed* ξ; it is not an
arbitrary per-place real bound or a free map F → C_p. -/
def AtBaseSlot.IsFirst (t : F) (δ : CpAt v) : Prop :=
  ∃ (r : RootSystem v (ActualCompletion.inducingEmbedding v t)) (u : P.H02),
    P.thetaH u=δ ∧ S.lift t=P.toH (P.bracket r)+P.toH P.xi*u

/-- An integral argument has an actual coefficient: the difference of
the algebraic and bracket lifts belongs to the ξ kernel. -/
theorem AtBaseSlot.first_exists (t : F) (ht : ‖ActualCompletion.inducingEmbedding v t‖≤1) :
    ∃ δ, S.IsFirst t δ := by
  let r := rootSystem v (ActualCompletion.inducingEmbedding v t) ht
  let diff := S.lift t - P.toH (P.bracket r)
  obtain ⟨f,fe⟩ := Ideal.Quotient.mk_surjective (I:=P.ideal2) diff
  have K : f ∈ RingHom.ker P.thetaInv := by
    rw [RingHom.mem_ker,← P.thetaH_mk f,fe]
    change P.thetaH (S.lift t-P.toH (P.bracket r))=0
    rw [map_sub,S.reduces_apply,P.thetaH_toH,P.bracket_eval,sub_self]
  rw [S.kernel,Ideal.mem_span_singleton] at K
  obtain ⟨a,ae⟩ := K
  let u := Ideal.Quotient.mk P.ideal2 a
  refine ⟨P.thetaH u,r,u,rfl,?_⟩
  have E : diff=P.toH P.xi*u := by
    rw [← fe,ae,map_mul]
    rfl
  change S.lift t - P.toH (P.bracket r)=P.toH P.xi*u at E
  exact eq_add_of_sub_eq' E

/-- Generate the identical public place jet from the source relation. -/
def AtBaseSlot.coeffChoices : CoefficientChoices v where
  isFirst := S.IsFirst
  representative := fun t =>
    if h : ‖ActualCompletion.inducingEmbedding v t‖≤1 then Classical.choose (S.first_exists t h)
    else 0
  valid := by
    intro t _ h
    simp only [dif_pos h]
    exact Classical.choose_spec (S.first_exists t h)

/-- Regularity is of ξ in A_inf[1/p], before taking the quotient.
It is not a false cancellation in the square-zero ring H02. -/
theorem IntegralPresentation.thetaH_of_xi_mul_eq (regular : Function.Injective (P.xiInv * ·))
    {u w : P.H02} (h : P.toH P.xi*u=P.toH P.xi*w) :
    P.thetaH u=P.thetaH w := by
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective (I:=P.ideal2) u
  obtain ⟨b,rfl⟩ := Ideal.Quotient.mk_surjective (I:=P.ideal2) w
  have H : (Ideal.Quotient.mk P.ideal2) (P.xiInv*(a-b))=0 := by
    change Ideal.Quotient.mk P.ideal2 P.xiInv * Ideal.Quotient.mk P.ideal2 a =
      Ideal.Quotient.mk P.ideal2 P.xiInv * Ideal.Quotient.mk P.ideal2 b at h
    rw [mul_sub,map_sub,map_mul,map_mul,h,sub_self]
  obtain ⟨k,E⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp H)
  have L : a-b=P.xiInv*k := regular (E.trans (by ring))
  have M := congrArg P.thetaInv L
  rw [map_sub,map_mul,P.thetaInv_xi,zero_mul,sub_eq_zero] at M
  simpa only [P.thetaH_mk] using M

/-- Unique evaluated quotient for each fixed root system.
Changing the root system can change the coefficient. -/
theorem AtBaseSlot.coefficient_unique_one_bracket
    (t : F) (r : RootSystem v (ActualCompletion.inducingEmbedding v t)) {u w : P.H02}
    (hu : S.lift t=P.toH (P.bracket r)+P.toH P.xi*u)
    (hw : S.lift t=P.toH (P.bracket r)+P.toH P.xi*w) :
    P.thetaH u=P.thetaH w :=
  P.thetaH_of_xi_mul_eq S.regular (add_left_cancel (hu.symm.trans hw))

/-- Narrow typed form of Beal Lemma 4.1 on the source's actual
coefficient relation. The valuation conclusions are in log(p) units;
the ramification input has absolute, not relative, index. -/
structure Beal41 (Tame : F → ℕ → Prop) : Prop where
  tame : ∀ t (e : ℕ) (δ : CpAt v),
    t≠0 → ‖ActualCompletion.inducingEmbedding v t‖≤1 → 0<e → Tame t e →
    S.IsFirst t δ →
    (((-log ‖ActualCompletion.inducingEmbedding v t‖)-log (NumberFieldWeights.p v:ℝ):ℝ):WithTop ℝ)
      ≤ ActualPadicChart.ν (NumberFieldWeights.p v) δ ∧
    ((((e:ℝ)⁻¹-1)*log (NumberFieldWeights.p v:ℝ):ℝ):WithTop ℝ)
      ≤ ActualPadicChart.ν (NumberFieldWeights.p v) δ
  affinePolynomial : ∀ t (δ ε : CpAt v),
    ‖ActualCompletion.inducingEmbedding v t‖≤1 →
    ‖ActualCompletion.inducingEmbedding v (1-t)‖≤1 →
    S.IsFirst t δ → S.IsFirst (1-t) ε → ‖δ+ε‖≤1
  fixedXiChange : ∀ t (δ ε : CpAt v), t≠0 → ‖ActualCompletion.inducingEmbedding v t‖≤1 →
    S.IsFirst t δ → S.IsFirst t ε →
      ‖δ/ActualCompletion.inducingEmbedding v t-ε/ActualCompletion.inducingEmbedding v t‖≤1

theorem Beal41.toLemma41At {Tame : F → ℕ → Prop} (B : Beal41 S Tame) :
    Lemma41At S.coeffChoices.placeJet Tame :=
  ⟨B.tame,B.affinePolynomial,B.fixedXiChange⟩

/-- Narrow Lemma 2.4 statement on this source relation. The same
literal slot reader is passed to the source global theorem. This
includes all valid brackets, not just the chosen representative. -/
def isolatedSource {A : V F → Type*} [∀ v, CommRing (A v)]
    {P : (v : V F) → IntegralPresentation v (A v)}
    (family : ∀ v, AtBaseSlot (P v)) (read : SlotRead F) : Prop :=
  ∀ (v : V F) (i : Fin 3) (t : F) (δ : CpAt v) (depth shift : ℝ),
    t≠0 → ‖ActualCompletion.inducingEmbedding v t‖≤1 →
    (family v).IsFirst t δ →
    ActualPadicChart.ν (NumberFieldWeights.p v) (ActualCompletion.inducingEmbedding v t) =
      (depth:WithTop ℝ) →
    0≤shift →
    read v i t shift = StrongRudin.SpectralSlice.I₂ depth
      (OddHandoff.capCoefficient depth (ActualPadicChart.jetValue (NumberFieldWeights.p v) δ)) shift

theorem isolatedSource.toSource24 {A : V F → Type*} [∀ v, CommRing (A v)]
    {P : (v : V F) → IntegralPresentation v (A v)}
    {family : ∀ v, AtBaseSlot (P v)} {read : SlotRead F}
    (H : isolatedSource family read) :
    Source24 (fun v => (family v).coeffChoices.placeJet) read := by
  intro v i t depth shift N I OK D P₀
  exact H v i t ((family v).coeffChoices.representative t) depth shift N I OK D P₀

section Canonical

variable [IsGalois ℚ F]
variable {A₀ : V F → Type*} [∀ v, CommRing (A₀ v)]
variable {P₀ : (v : V F) → IntegralPresentation v (A₀ v)}

/-- Both the absolute spectral source and Beal use the same genuine H02
coefficient carrier at every place. The finite-word cut and mass are
not source fields. ordinaryTame is the separately tracked membership
transport from the unramified actual completion, not a payoff bound. -/
structure CanonicalSource
    (family : ∀ v, AtBaseSlot (P₀ v)) (Tame : V F → F → ℕ → Prop)
    (read : SlotRead F) : Prop where
  beal : ∀ v, Beal41 (family v) (Tame v)
  isolated : isolatedSource family read
  stableHeight : Source21 read (Real.eulerMascheroniConstant+log (2*Real.pi))
  ordinaryTame : ∀ v : V F, NumberFieldWeights.e v=1 → ∀ t, Tame v t 1

/-- Supply precisely Rspec with the canonical support, actual
discriminant, actual source weights, real gamma, and the same J as
the already assembled odd and dyadic estimates. -/
def CanonicalSource.inputs
    {family : ∀ v, AtBaseSlot (P₀ v)} {Tame : V F → F → ℕ → Prop} {read : SlotRead F}
    (src : CanonicalSource family Tame read)
    {q a : ℤ} {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0<x i) (hit : ∀ i, (x i)^2=a+q*n i)
    (D : Lifts F n x) :
    letI := canonicalWindowFintype hn hx hit D
    ∀ u, MarkSpectralInput D ↑(canonicalExtra D)
      (sharedDerivative (fun w => (family w).coeffChoices.placeJet)) u := by
  letI := canonicalWindowFintype hn hx hit D
  exact allMarkSpectralInputs_of_discriminant (fun w => (family w).coeffChoices.placeJet)
    hn hx hit D ↑(canonicalExtra D) (discrSupport_subset_canonicalExtra D) Tame
    (fun v => (src.beal v).toLemma41At) src.ordinaryTame read
    src.isolated.toSource24 src.stableHeight

/-- The project ingress with no independent CoefficientChoices or Rspec
parameters. Only the exact source theorems/carrier, genuine odd-place
inputs and the remaining dyadic local bound are exposed. -/
theorem CanonicalSource.windowEstimates
    {family : ∀ v, AtBaseSlot (P₀ v)} {Tame : V F → F → ℕ → Prop} {read : SlotRead F}
    (src : CanonicalSource family Tame read)
    {q a : ℤ} {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0<x i) (hit : ∀ i, (x i)^2=a+q*n i)
    (cp : IsCoprime a q) (dv : 8 ∣ q)
    (D : Lifts F n x) (coh : OddHandoff.CoherentSquare D)
    (M : ∀ v : WindowPlace D ↑(canonicalExtra D), ∀ odd : (Q F).prime v.val≠2,
      OddHandoff.SignedMinorInput D ((Q F).oddRealOrder v.val odd) ((Q F).prime v.val))
    (ram : ∀ v : WindowPlace D ↑(canonicalExtra D), ∀ odd : (Q F).prime v.val≠2,
      OddHandoff.TameRatioWitness (Q F) D v.val odd (M v odd) Tame)
    (D2 : ∀ (u : MarkIndex) (v : WindowPlace D ↑(canonicalExtra D)),
      let der := sharedDerivative (fun w => (family w).coeffChoices.placeJet)
      let Z := placeList D ↑(canonicalExtra D) der
      let z := finalMark D u
      Z.p v=2 → -(17/4)*log 2 + 2*max (Z.rawLog v z.1) (Z.rawLog v z.2) ≤ der z v.val) :
    let m := progressionLogRoot q a (n 4)
    let o := log (oddComplement (windowProductNat n))
    let r := pivotLog (fun i => n i)
    ∃ B G : ℝ, G+B+m+(o-r)/12 ≤ 2*value q a n-0.7 ∧
      0.021*(m-r/2)-3*o/8-r/8 ≤ G ∧ -(17/4)*log 2 ≤ B := by
  let fin := canonicalWindowFintype hn hx hit D
  exact @shared_window_estimates F _ _ q a n x hn hx hit cp dv D coh ↑(canonicalExtra D)
    (arithmeticSupport_subset_canonicalExtra D) fin (fun w => (family w).coeffChoices) Tame
    (fun v => (src.beal v).toLemma41At) M ram (src.inputs hn hx hit D) D2


end Canonical

end
end StrongRudin.FixedPivot.FontaineSource

#print axioms StrongRudin.FixedPivot.FontaineSource.AtBaseSlot.first_exists
#print axioms StrongRudin.FixedPivot.FontaineSource.AtBaseSlot.coefficient_unique_one_bracket
#print axioms StrongRudin.FixedPivot.FontaineSource.CanonicalSource.inputs
#print axioms StrongRudin.FixedPivot.FontaineSource.CanonicalSource.windowEstimates
