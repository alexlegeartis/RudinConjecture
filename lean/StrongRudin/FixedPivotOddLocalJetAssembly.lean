import StrongRudin.FixedPivotLocalJet
import StrongRudin.FixedPivotPublishedSpectral
import StrongRudin.FixedPivotSelectedPlaceMinor

namespace StrongRudin.FixedPivot.FontaineSource
open Real Polynomial FontaineBridge SpectralPaper NumberFieldWindow OddHandoff StrongRudin.Archimedean
open scoped NumberField IntermediateField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
local notation "p[" v "]" => NumberFieldWeights.p v
local instance localOddPrime (v : V F) : Fact p[v].Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local instance localOddNonunit (v : V F) : Fact (¬ IsUnit (p[v] : 𝓞_ℂ_[p[v]])) :=
  ⟨cpInt_prime_nonunit p[v]⟩
local notation "C[" v "]" => actualIntegralPresentation v

/-- A smaller tame completion need not contain the global number field.
The algebraic lifts of just the one common element still coincide. -/
theorem LocalJet.lift_eq_at_same_image {v : V F} {E : Type*} [Field E] [Algebra ℚ_[p[v]] E]
    (J : LocalJet v E) {u : E} {t : F}
    (h : J.emb u = ActualCompletion.inducingEmbedding v t) :
    J.lift u=(actualBaseSlot v).lift t := by
  let A := C[v].H02
  let θ := C[v].thetaH
  let G := (actualBaseSlot v).lift
  let g := ActualCompletion.inducingEmbedding v
  let b : ℚ →+* E := (algebraMap ℚ_[p[v]] E).comp (algebraMap ℚ ℚ_[p[v]])
  let r : ℚ →+* A := G.comp (algebraMap ℚ F)
  let P := minpoly ℚ t
  have cmp : J.emb.toRingHom.comp b = g.comp (algebraMap ℚ F) := Subsingleton.elim _ _
  have rs : J.lift.comp b = r := Subsingleton.elim _ _
  have θG : θ (G t)=g t := (actualBaseSlot v).reduces_apply t
  have θJ : θ (J.lift u)=g t := (J.reduces_apply u).trans h
  have zF : P.eval₂ (algebraMap ℚ F) t=0 := minpoly.aeval ℚ t
  have zE : P.eval₂ b u=0 := by
    apply J.emb.injective
    change J.emb.toRingHom (P.eval₂ b u) = J.emb.toRingHom 0
    rw [hom_eval₂]
    change P.eval₂ (J.emb.toRingHom.comp b) (J.emb u)=J.emb.toRingHom 0
    rw [show J.emb u=g t from h,cmp,← hom_eval₂,zF,map_zero,map_zero]
  have g0 : P.eval₂ r (G t)=0 := by
    change P.eval₂ (G.comp (algebraMap ℚ F)) (G t)=0
    rw [← hom_eval₂,zF,map_zero]
  have j0 : P.eval₂ r (J.lift u)=0 := by rw [← rs,← hom_eval₂,zE,map_zero]
  let ε := J.lift u-G t
  have hz : θ ε=0 := by change θ (J.lift u-G t)=0; rw [map_sub,θJ,θG,sub_self]
  have hsq : ε^2=0 := by
    rw [pow_two]
    exact actualThetaH_squareZero v hz hz
  let d := P.derivative.eval₂ r (G t)
  have zero : d*ε=0 := by
    have T := eval_add_of_sq_eq_zero (P.map r) (G t) ε hsq
    rw [derivative_map,← eval₂_eq_eval_map,← eval₂_eq_eval_map,← eval₂_eq_eval_map,
      g0,zero_add] at T
    have J_eq : G t+ε=J.lift u := by unfold ε; ring
    rw [J_eq,j0] at T
    exact T.symm
  have de : d = G (aeval t P.derivative) := by
    change P.derivative.eval₂ (G.comp (algebraMap ℚ F)) (G t) = _
    rw [← hom_eval₂,aeval_def]
  have nonzero : aeval t P.derivative ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ t).aeval_derivative_ne_zero (minpoly.aeval ℚ t)
  have unit : IsUnit d := by rw [de]; exact (isUnit_iff_ne_zero.mpr nonzero).map G
  exact sub_eq_zero.mp (unit.mul_left_cancel (zero.trans (mul_zero d).symm))

theorem LocalJet.first_iff_at_same_image {v : V F} {E : Type*} [Field E] [Algebra ℚ_[p[v]] E]
    (J : LocalJet v E) {u : E} {t : F}
    (h : J.emb u = ActualCompletion.inducingEmbedding v t) (δ : CpAt v) :
    J.IsFirst u δ ↔ (actualBaseSlot v).IsFirst t δ := by
  have hl := J.lift_eq_at_same_image h
  unfold LocalJet.IsFirst AtBaseSlot.IsFirst
  simp only [hl]
  generalize J.emb u = x at h ⊢
  rw [h]

/-- The source tame estimate on the genuine finite local extension:
one uses the embedded field and its exact log-value group from TameInCp,
not an invented local derivative or a containing copy of global F. -/
def LocalTameDerivativeSource (F : Type*) [Field F] [NumberField F] : Prop :=
  ∀ (v : V F) (E : IntermediateField ℚ_[p[v]] (CpAt v))
    (finiteE : Module.Finite ℚ_[p[v]] E) (u : E) (e : ℕ) (δ : CpAt v),
    let term : CpAt v := u.val
    letI := finiteE
    let J := localJetOfFinite (v:=v) E.val
    u≠0 → ‖term‖≤1 → 0<e → ¬p[v]∣e →
      (∀ r : ℝ, (∃ y : CpAt v, y∈E ∧ y≠0 ∧ -log ‖y‖=r) ↔
        ∃ k : ℤ, r=(k:ℝ)/(e:ℝ)*log (p[v]:ℝ)) →
      J.IsFirst u δ →
      (((-log ‖term‖)-log (p[v]:ℝ):ℝ):WithTop ℝ) ≤ ActualPadicChart.ν p[v] δ ∧
      ((((e:ℝ)⁻¹-1)*log (p[v]:ℝ):ℝ):WithTop ℝ) ≤ ActualPadicChart.ν p[v] δ

/-- The actual local Beal statement gives precisely the previously open
published-derivative input, even when the witness extension contains
only the chart argument and not all of the canonical radical field. -/
theorem PublishedTameDerivative.ofLocal (S : LocalTameDerivativeSource F) :
    PublishedTameDerivative F := by
  intro v t e δ tn ti ep tam first
  obtain ⟨tame,E,finiteE,hE,orders⟩ := tam
  let u : E := ⟨ActualCompletion.inducingEmbedding v t,hE⟩
  let fin := finiteE
  let J := @localJetOfFinite F _ _ v E _ _ fin E.val
  have hu : u≠0 := by
    intro H
    have H0 : ActualCompletion.inducingEmbedding v t = 0 :=
      congrArg (fun y : E => (y:CpAt v)) H
    exact (map_ne_zero (ActualCompletion.inducingEmbedding v)).mpr tn H0
  have eq : J.emb u = ActualCompletion.inducingEmbedding v t := rfl
  exact S v E finiteE u e δ hu ti ep tame orders ((J.first_iff_at_same_image eq δ).mpr first)

theorem oddBeal_of_local (B : LocalTameDerivativeSource F) :
    BealFirstCoeff (Q F) (actualJetValue (fun v => (actualBaseSlot v).coeffChoices.placeJet))
      ActualCompletion.TameInCp :=
  bealFirstCoeff_from_lemma41 (fun v => (actualBaseSlot v).coeffChoices.placeJet)
    ActualCompletion.TameInCp (fun v =>
      ((actualBaseSlot v).beal_of_tame (actualIntegralLocalLaws v)
        (PublishedTameDerivative.ofLocal B v)).toLemma41At)

private theorem pivotRoot_coprime {q a : ℤ} {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (cp : IsCoprime a q) (hit : ∀ i, (x i)^2=a+q*n i) : IsCoprime (x 4) q := by
  obtain ⟨r,s,H⟩ := cp
  refine ⟨r*x 4,s-r*n 4,?_⟩
  linear_combination H+r*hit 4

/-- The table on every retained odd prime is computed from the actual
place and canonical radicals, not passed as an independent hypothesis. -/
def canonicalOddSignedTable {q a : ℤ} {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (hq : q≠0) (hn : StrictMono n) (hx : ∀ i, 0<x i) (hit : ∀ i, (x i)^2=a+q*n i)
    (cp : IsCoprime a q)
    (v : V (CanonOddField n x)) (odd : (Q (CanonOddField n x)).prime v ≠ 2) :
    SignedMinorInput (CanonicalRadicalField.lifts n x)
      ((Q (CanonOddField n x)).oddRealOrder v odd) ((Q (CanonOddField n x)).prime v) :=
  GlobalFinitePlaces.signedMinorInputAt (CanonicalRadicalField.lifts n x) v odd
    hq hn hx (pivotRoot_coprime cp hit) (fun k => by rw [hit,add_comm])

/-- Odd second inequality on precisely the same place list and
coefficient choices as the spectral conclusion. The distinct remaining
arithmetic input is the actual leaf-by-leaf tame membership and its
small ordinary index; the local Beal estimate itself remains explicit. -/
theorem radical_odd_of_local_source
    {q a : ℤ} {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (hq : q≠0) (hn : StrictMono n) (hx : ∀ i, 0<x i) (hit : ∀ i, (x i)^2=a+q*n i)
    (cp : IsCoprime a q) (dv : 8 ∣ q)
    (B : LocalTameDerivativeSource (CanonOddField n x))
    (ram :
      let D := CanonicalRadicalField.lifts n x
      let Q₀ := Q (CanonOddField n x)
      ∀ (v : WindowPlace D ↑(canonicalExtra D)) (odd : Q₀.prime v.val ≠ 2),
        TameRatioWitness Q₀ D v.val odd (canonicalOddSignedTable hq hn hx hit cp v.val odd)
          ActualCompletion.TameInCp) :
    let D := CanonicalRadicalField.lifts n x
    letI := canonicalWindowFintype hn hx hit D
    let der := sharedDerivative (fun w => (actualBaseSlot w).coeffChoices.placeJet)
    let Z := placeList D ↑(canonicalExtra D) der
    0.021*(progressionLogRoot q a (n 4)-pivotLog (fun i => (n i:ℝ))/2) -
      3*log (oddComplement (windowProductNat n):ℝ)/8 -
      pivotLog (fun i => (n i:ℝ))/8 ≤ finalPivotMean D Z.terms.Gfun := by
  let D := CanonicalRadicalField.lifts n x
  let J (v : V (CanonOddField n x)) := (actualBaseSlot v).coeffChoices.placeJet
  let fin := canonicalWindowFintype hn hx hit D
  exact @actual_odd_at_places (CanonOddField n x) (V (CanonOddField n x)) _ _
    n x q a hn hx hit cp dv (Q _) D (canonicalSquare n x) ↑(canonicalExtra D)
    (arithmeticSupport_subset_canonicalExtra D) fin (actualJetValue J)
    (spectralChoiceDerivative J) ActualCompletion.TameInCp (oddBeal_of_local B)
    (fun v odd => canonicalOddSignedTable hq hn hx hit cp v.val odd) ram


end
end StrongRudin.FixedPivot.FontaineSource

#print axioms StrongRudin.FixedPivot.FontaineSource.LocalJet.lift_eq_at_same_image
#print axioms StrongRudin.FixedPivot.FontaineSource.LocalJet.first_iff_at_same_image
#print axioms StrongRudin.FixedPivot.FontaineSource.PublishedTameDerivative.ofLocal

#print axioms StrongRudin.FixedPivot.FontaineSource.radical_odd_of_local_source
