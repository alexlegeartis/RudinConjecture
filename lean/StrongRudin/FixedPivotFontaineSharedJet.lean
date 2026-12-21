import StrongRudin.FixedPivotOddActual
import StrongRudin.FixedPivotPadicCompatibility

namespace StrongRudin.FixedPivot
open Real OddHandoff
open scoped NumberField
noncomputable section

namespace ActualPadicChart
variable (p : ℕ) [Fact p.Prime]

/-- The finite representation of a Fontaine coefficient valuation.
None means +infinity, not log 0. -/
def jetValue (δ : ℂ_[p]) : Option ℝ := by
  classical
  exact if δ=0 then none else some (-log ‖δ‖)

theorem clip_jetValue (c : ℝ) (δ : ℂ_[p]) :
    ((capCoefficient c (jetValue p δ):ℝ):WithTop ℝ) =
      min (c:WithTop ℝ) (ν p δ) := by
  by_cases z : δ=0
  · rw [jetValue,if_pos z,capCoefficient,ν,if_pos z,min_eq_left le_top]
  · simp only [jetValue,if_neg z,capCoefficient,ν,WithTop.coe_min]

theorem jetValue_some {δ : ℂ_[p]} {a : ℝ} (h : jetValue p δ = some a) :
    ν p δ = (a:WithTop ℝ) := by
  by_cases z : δ=0
  · rw [jetValue,if_pos z] at h
    cases h
  · have H : -log ‖δ‖=a := by simpa only [jetValue,if_neg z,Option.some.injEq] using h
    simp only [ν,if_neg z,H]

/-- The affine polynomial relation X+Y=1 at ordinary reduction:
the two clipped coefficient valuations agree under the precise
integral SUM law, not an asserted equality of raw coefficients. -/
theorem clipped_complement (δ ε : ℂ_[p]) (bound : ‖δ+ε‖≤1) :
    min (0:WithTop ℝ) (ν p δ) = min (0:WithTop ℝ) (ν p ε) := by
  have h : ‖δ-(-ε)‖ ≤ ‖(1:ℂ_[p])‖ := by simpa using bound
  have H := antitone_norm p h
  have n1 : ν p (1:ℂ_[p]) = 0 := by simp [ν]
  rw [n1] at H
  have E := NumberFieldWindow.clipped_jet_agrees (ν p) (nu_neg p) (nu_add p) (c:=0) H
  simpa only [nu_neg,WithTop.coe_zero] using E

end ActualPadicChart

namespace NumberFieldWindow
open OddHandoff.RealOrder
variable {F : Type*} [Field F] [NumberField F]

/-- The actual two chart arguments coincide at marked reduction.
The only alternative is the ordinary branch of the equal-coordinate
log chart, where they are complementary units and c is zero. -/
theorem odd_spectral_chart_cases (w : NumberField.FinitePlace F)
    (odd : (GlobalFinitePlaces.ofNumberField F).prime w≠2) (z : F×F)
    (hb : z.2≠0) (hd : z.2-z.1≠0) :
    oddChartArgument (GlobalFinitePlaces.ofNumberField F) w odd z = chartT w z ∨
      ((GlobalFinitePlaces.ofNumberField F).markDepth w z.1 z.2=0 ∧
        chartT w z = 1-oddChartArgument (GlobalFinitePlaces.ofNumberField F) w odd z) := by
  let Q := GlobalFinitePlaces.ofNumberField F
  let V := Q.oddRealOrder w odd
  let a := V.ν z.1
  let b := V.ν z.2
  let c := V.ν (z.2-z.1)
  let L : ℝ := log (Q.prime w:ℝ)
  have Lpos : 0 < L := Q.prime_log_pos w
  have A : Q.normalized w z.1= -a*L := Q.oddRealOrder_raw w odd z.1
  have B : Q.normalized w z.2= -b*L := Q.oddRealOrder_raw w odd z.2
  have C : Q.normalized w (z.2-z.1)= -c*L := Q.oddRealOrder_raw w odd (z.2-z.1)
  have E : chartT w z =
      if Q.normalized w z.1<Q.normalized w z.2 then z.1/z.2
      else if Q.normalized w z.2<Q.normalized w z.1 then z.2/z.1
      else (z.2-z.1)/z.2 := rfl
  have T : oddChartArgument Q w odd z=flagArgument (tag3 a b c) z := rfl
  change oddChartArgument Q w odd z = chartT w z ∨ (Q.markDepth w z.1 z.2=0 ∧ _)
  rw [T,E,A,B]
  by_cases lo : b<a
  · have l : -a*L < -b*L := mul_lt_mul_of_pos_right (neg_lt_neg lo) Lpos
    exact Or.inl (by rw [tag3,if_pos lo,if_pos l]; rfl)
  · by_cases hi : a<b
    · have l : -b*L < -a*L := mul_lt_mul_of_pos_right (neg_lt_neg hi) Lpos
      exact Or.inl (by rw [tag3,if_neg lo,if_pos hi,if_neg l.not_gt,if_pos l]; rfl)
    · have eq : a=b := le_antisymm (le_of_not_gt lo) (le_of_not_gt hi)
      have lin : (z.2-z.1)/z.2=1-z.1/z.2 := by field_simp [hb]
      have na : ¬ -a*L < -b*L := by rw [eq]; exact lt_irrefl _
      have nb : ¬ -b*L < -a*L := by rw [eq]; exact lt_irrefl _
      by_cases marked : a<c
      · exact Or.inl (by rw [tag3,if_neg lo,if_neg hi,if_pos marked,if_neg na,if_neg nb,lin]; rfl)
      · have d : a≤c := by
          have low := V.sub_bound hd
          change min b a ≤ c at low
          simpa only [← eq,min_self] using low
        have ec : a=c := le_antisymm d (le_of_not_gt marked)
        refine Or.inr ⟨?_,?_⟩
        · unfold GlobalFinitePlaces.markDepth
          rw [A,B,C,← eq,← ec,max_self,min_self,min_self,sub_self]
        · rw [tag3,if_neg lo,if_neg hi,if_neg marked,if_neg na,if_neg nb,lin]
          rfl

end NumberFieldWindow
end
end StrongRudin.FixedPivot

namespace StrongRudin.FixedPivot
open Real OddHandoff ActualPadicChart
open scoped NumberField
noncomputable section

namespace FontaineBridge
variable {F : Type*} [Field F] [NumberField F]
local instance factPrimeAt (v : NumberField.FinitePlace F) : Fact (NumberFieldWeights.p v).Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

abbrev CpAt (v : NumberField.FinitePlace F) := ℂ_[NumberFieldWeights.p v]

/-- At one actual place, a chosen isometric realization and the available
Fontaine first-coefficient choices in Cp. The relation is indexed by the
same algebraic argument and one fixed generator ξ. No existence of ξ
or construction of the relation is presumed by the adapter. -/
structure PlaceJet (v : NumberField.FinitePlace F) where
  embedding : F →+* CpAt v
  induces : UnitTest (NumberFieldWeights.p v) v embedding
  isFirst : F → CpAt v → Prop
  representative : F → CpAt v
  valid : ∀ t, t≠0 → ‖embedding t‖≤1 → isFirst t (representative t)

/-- Literal inputs from Beal Lemma 4.1. The source valuation is normalized
by v(p)=1; the displayed inequalities are in actual Cp log(p) units.
Complement is the polynomial rule for X+Y−1. Choice is the integral
ambiguity of ∂log for different brackets with the same ξ. Tame is
external membership in a finite tame extension with absolute index e. -/
structure Lemma41At {v : NumberField.FinitePlace F} (P : PlaceJet v)
    (Tame : F → ℕ → Prop) : Prop where
  tame : ∀ t (e : ℕ) (δ : CpAt v),
    t≠0 → ‖P.embedding t‖≤1 → 0<e → Tame t e → P.isFirst t δ →
      (((-log ‖P.embedding t‖)-log (NumberFieldWeights.p v:ℝ):ℝ):WithTop ℝ)
        ≤ ν (NumberFieldWeights.p v) δ ∧
      ((((e:ℝ)⁻¹-1)*log (NumberFieldWeights.p v:ℝ):ℝ):WithTop ℝ)
        ≤ ν (NumberFieldWeights.p v) δ
  complement : ∀ t (δ ε : CpAt v),
    ‖P.embedding t‖≤1 → ‖P.embedding (1-t)‖≤1 →
    P.isFirst t δ → P.isFirst (1-t) ε → ‖δ+ε‖≤1
  choice : ∀ t (δ ε : CpAt v),
    t≠0 → ‖P.embedding t‖≤1 →
    P.isFirst t δ → P.isFirst t ε → ‖δ/P.embedding t - ε/P.embedding t‖≤1

abbrev Q (F : Type*) [Field F] [NumberField F] :=
  GlobalFinitePlaces.ofNumberField F

variable (J : ∀ v : NumberField.FinitePlace F, PlaceJet v)

def actualJetValue (s : F) (v : NumberField.FinitePlace F) : Option ℝ :=
  jetValue (NumberFieldWeights.p v) ((J v).representative s)

def spectralChoiceDerivative (z : F×F) (v : NumberField.FinitePlace F) : ℝ :=
  (actualJetValue J (NumberFieldWindow.chartT v z) v).getD ((Q F).markDepth v z.1 z.2)

/-- The single derivative representative on the real CommonPlaceList.
Odd rows use the original odd integral parameter; the dyadic chart uses
the original spectral parameter. Equality of clipped values is proved
below rather than asserted at the raw derivative level. -/
def sharedDerivative : F×F → NumberField.FinitePlace F → ℝ :=
  commonChartDerivative (Q F) (actualJetValue J) (spectralChoiceDerivative J)

private theorem norm_le_one_of_log (v : NumberField.FinitePlace F) {t : F}
    (h : log ‖(J v).embedding t‖ ≤ 0) : ‖(J v).embedding t‖≤1 := by
  by_contra ht
  exact (not_lt_of_ge h) (log_pos (lt_of_not_ge ht))

theorem odd_normalized_jet_argument (v : NumberField.FinitePlace F)
    (odd : (Q F).prime v ≠ 2) {s : F} (sn : s≠0) :
    -log ‖(J v).embedding s‖ =
      ((Q F).oddRealOrder v odd).ν s * log ((Q F).prime v:ℝ) := by
  rw [normalized_log_eq_of_unit_test (NumberFieldWeights.p v) v rfl
    (J v).embedding (J v).induces sn,(Q F).oddRealOrder_raw v odd]
  ring

/-- Apply the exact Beal numerical bound to the same Cp jet used in
the shared derivative. Converted finite values alone are returned to
the old BealFirstCoeff interface. -/
theorem bealFirstCoeff_from_lemma41
    (Tame : NumberField.FinitePlace F → F → ℕ → Prop)
    (source : ∀ v, Lemma41At (J v) (Tame v)) :
    BealFirstCoeff (Q F) (actualJetValue J) Tame := by
  intro v odd s e sn si he H a ha
  have K := odd_normalized_jet_argument J v odd sn
  have hL : 0 ≤ log ((Q F).prime v:ℝ) := ((Q F).prime_log_pos v).le
  have nlog : log ‖(J v).embedding s‖≤0 := by
    have H := mul_nonneg si hL
    linarith only [K,H]
  have integ := norm_le_one_of_log J v nlog
  have first := (J v).valid s sn integ
  have h := (source v).tame s e ((J v).representative s) sn integ he H first
  have val := jetValue_some (NumberFieldWeights.p v) ha
  rw [val,WithTop.coe_le_coe,WithTop.coe_le_coe] at h
  have h0 := h.1
  change -log ‖(J v).embedding s‖ - log ((Q F).prime v:ℝ) ≤ a at h0
  rw [K] at h0
  exact ⟨by simpa only [sub_mul,one_mul] using h0,h.2⟩

end FontaineBridge
end
end StrongRudin.FixedPivot

namespace StrongRudin.FixedPivot
open Real OddHandoff ActualPadicChart StrongRudin.Archimedean
open scoped NumberField
noncomputable section

namespace FontaineBridge
variable {F : Type*} [Field F] [NumberField F]
local instance factPrimeAt' (v : NumberField.FinitePlace F) : Fact (NumberFieldWeights.p v).Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
variable (J : ∀ v : NumberField.FinitePlace F, PlaceJet v)
variable {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

private theorem cap_eq_getD (c : ℝ) (o : Option ℝ) :
    capCoefficient c o = min c (o.getD c) := by
  cases o <;> simp [capCoefficient]

private theorem oddArg_ne (v : NumberField.FinitePlace F) (odd : (Q F).prime v≠2) {z : F×F}
    (a : z.1≠0) (b : z.2≠0) (c : z.2-z.1≠0) :
    oddChartArgument (Q F) v odd z≠0 := by
  unfold oddChartArgument
  cases ((Q F).oddRealOrder v odd).localFlag z
  · exact div_ne_zero a b
  · exact div_ne_zero a b
  · change 1-z.1/z.2≠0
    rw [show 1-z.1/z.2=(z.2-z.1)/z.2 by field_simp [b]]
    exact div_ne_zero c b
  · exact div_ne_zero b a

private theorem oddArg_integral (v : NumberField.FinitePlace F) (odd : (Q F).prime v≠2)
    {z : F×F} (a : z.1≠0) (b : z.2≠0) (c : z.2-z.1≠0) :
    ‖(J v).embedding (oddChartArgument (Q F) v odd z)‖ ≤ 1 := by
  let V := (Q F).oddRealOrder v odd
  let s := oddChartArgument (Q F) v odd z
  have E := odd_normalized_jet_argument J v odd (oddArg_ne v odd a b c)
  have w : 0 ≤ V.localWidth z := by
    unfold RealOrder.localWidth RealOrder.width3
    exact sub_nonneg.mpr (((min_le_left _ _).trans (min_le_left _ _)).trans
      ((le_max_left _ _).trans (le_max_left _ _)))
  have sign : 0 ≤ V.ν s := (actual_flag_argument_order V a b c).symm ▸ w
  have Hp := mul_nonneg sign ((Q F).prime_log_pos v).le
  apply norm_le_one_of_log J v
  change log ‖(J v).embedding s‖ ≤ 0
  linarith only [E,Hp]

theorem spectralChart_depth (v : NumberField.FinitePlace F)
    {z : F×F} (a : z.1≠0) (b : z.2≠0) (c : z.2-z.1≠0) :
    ν (NumberFieldWeights.p v) ((J v).embedding (NumberFieldWindow.chartT v z)) =
      (((Q F).markDepth v z.1 z.2:ℝ):WithTop ℝ) := by
  obtain ⟨A,B⟩ := z
  exact chart_depth_in_Cp _ v rfl (J v).embedding (J v).induces A B a b c

private theorem spectralArg_ne (v : NumberField.FinitePlace F) {z : F×F}
    (a : z.1≠0) (b : z.2≠0) (c : z.2-z.1≠0) :
    NumberFieldWindow.chartT v z≠0 := by
  obtain ⟨A,B⟩ := z
  exact NumberFieldWindow.chart_parameter_ne_zero v A B a b c

theorem spectralChart_integral (v : NumberField.FinitePlace F)
    {z : F×F} (a : z.1≠0) (b : z.2≠0) (c : z.2-z.1≠0) :
    ‖(J v).embedding (NumberFieldWindow.chartT v z)‖ ≤ 1 := by
  let t := NumberFieldWindow.chartT v z
  have tn : (J v).embedding t≠0 := (map_ne_zero (J v).embedding).mpr
    (spectralArg_ne v a b c)
  have dep := spectralChart_depth J v a b c
  rw [ν,if_neg tn,WithTop.coe_inj] at dep
  apply norm_le_one_of_log J v
  have nz := (Q F).markDepth_nonneg v z.1 z.2
  linarith only [dep,nz]

/-- At odd p the argument difference is only the ordinary complement
case. The clipped coefficients agree, without identifying the raw jets. -/
theorem odd_spectral_clipped (v : NumberField.FinitePlace F) (odd : (Q F).prime v ≠ 2)
    {Tame : F → ℕ → Prop} (B : Lemma41At (J v) Tame)
    {z : F×F} (a : z.1≠0) (b : z.2≠0) (c : z.2-z.1≠0) :
    let depth : WithTop ℝ := ((Q F).markDepth v z.1 z.2:ℝ)
    min depth (ν (NumberFieldWeights.p v) ((J v).representative (oddChartArgument (Q F) v odd z))) =
      min depth (ν (NumberFieldWeights.p v) ((J v).representative (NumberFieldWindow.chartT v z))) := by
  let p := NumberFieldWeights.p v
  let s := oddChartArgument (Q F) v odd z
  let t := NumberFieldWindow.chartT v z
  change min (((Q F).markDepth v z.1 z.2:ℝ):WithTop ℝ) (ν p ((J v).representative s))
    = min _ (ν p ((J v).representative t))
  rcases NumberFieldWindow.odd_spectral_chart_cases v odd z b c with stay | ⟨zero,flip⟩
  · change s=t at stay
    rw [stay]
  · change t=1-s at flip
    have Hs := oddArg_integral J v odd a b c
    have Ht : ‖(J v).embedding (1-s)‖≤1 := flip ▸ spectralChart_integral J v a b c
    have sn : s≠0 := oddArg_ne v odd a b c
    have tn : 1-s≠0 := flip ▸ spectralArg_ne v a b c
    have H := B.complement s ((J v).representative s) ((J v).representative (1-s)) Hs Ht
      ((J v).valid _ sn Hs) ((J v).valid _ tn Ht)
    rw [zero,WithTop.coe_zero,flip]
    exact clipped_complement p _ _ H

private theorem here_choice (v : NumberField.FinitePlace F)
    {Tame : F → ℕ → Prop} (B : Lemma41At (J v) Tame)
    {z : F×F} (a : z.1≠0) (b : z.2≠0) (c : z.2-z.1≠0)
    (δ : CpAt v) (legal : (J v).isFirst (NumberFieldWindow.chartT v z) δ) :
    let depth : WithTop ℝ := ((Q F).markDepth v z.1 z.2:ℝ)
    min depth (ν (NumberFieldWeights.p v) ((J v).representative (NumberFieldWindow.chartT v z))) =
      min depth (ν (NumberFieldWeights.p v) δ) := by
  let p := NumberFieldWeights.p v
  let t := NumberFieldWindow.chartT v z
  have tn : t≠0 := spectralArg_ne v a b c
  have jn : (J v).embedding t≠0 := (map_ne_zero (J v).embedding).mpr tn
  have H := spectralChart_integral J v a b c
  have P := B.choice t ((J v).representative t) δ tn H ((J v).valid _ tn H) legal
  have eq := clipped_of_integral_log_difference p ((J v).embedding t)
    ((J v).representative t) δ jn P
  rw [spectralChart_depth J v a b c] at eq
  exact eq

/-- On the exact shared CommonPlaceList, the one finite d used by the
odd estimate is the same clipped valuation as any valid spectral Cp
first coefficient (including the hypothetical zero coefficient). -/
theorem shared_d_matches_spectral (D : Lifts F n x) (ex : Set ℕ)
    (Tame : NumberField.FinitePlace F → F → ℕ → Prop)
    (source : ∀ w, Lemma41At (J w) (Tame w))
    (v : NumberFieldWindow.WindowPlace D ex) {z : F×F}
    (a : z.1≠0) (b : z.2≠0) (c : z.2-z.1≠0)
    (δ : CpAt v.val) (legal : (J v.val).isFirst (NumberFieldWindow.chartT v.val z) δ) :
    let Z := NumberFieldWindow.placeList D ex (sharedDerivative J)
    ((Z.d z v:ℝ):WithTop ℝ) =
      min (Z.c z v:WithTop ℝ) (ν (NumberFieldWeights.p v.val) δ) := by
  let w := v.val
  let d := spectralChoiceDerivative J
  let V := Q F
  let s := sharedDerivative J
  let Z := NumberFieldWindow.placeList D ex s
  let c₀ : ℝ := V.markDepth w z.1 z.2
  let p := NumberFieldWeights.p w
  change ((Z.d z v:ℝ):WithTop ℝ) = min (c₀:WithTop ℝ) (ν p δ)
  have choose := here_choice J w (source w) a b c δ legal
  rw [← choose]
  by_cases odd : V.prime w≠2
  · have D0 : Z.d z v = capCoefficient c₀ (actualJetValue J (oddChartArgument V w odd z) w) :=
      actualPlaceList_chartD V D ex (actualJetValue J) d v odd z
    rw [D0]
    change ((capCoefficient c₀ (jetValue p ((J w).representative (oddChartArgument V w odd z))):ℝ):WithTop ℝ) = _
    rw [clip_jetValue]
    exact odd_spectral_clipped J w odd (source w) a b c
  · change ((min c₀ (commonChartDerivative V (actualJetValue J) d z w):ℝ):WithTop ℝ) = _
    rw [commonChartDerivative,dif_neg odd]
    change ((min c₀ ((jetValue p ((J w).representative (NumberFieldWindow.chartT w z))).getD c₀):ℝ):WithTop ℝ) = _
    rw [← cap_eq_getD,clip_jetValue]

/-- The actual final mark has the four coefficient/depth hypotheses that
the isolated layer Lemma 2.4 needs, on the very derivative used by
bealFirstCoeff_from_lemma41. The integration and inequality of that
external Lemma 2.4 are not claimed here. -/
theorem shared_spectral_premises_at_finalMark {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0<x i) (hit : ∀ i, (x i)^2=a+q*(n i:ℤ))
    (D : Lifts F n x) (ex : Set ℕ) (u : MarkIndex)
    (Tame : NumberField.FinitePlace F → F → ℕ → Prop)
    (source : ∀ w, Lemma41At (J w) (Tame w))
    (v : NumberFieldWindow.WindowPlace D ex)
    (δ : CpAt v.val)
    (ok : (J v.val).isFirst (NumberFieldWindow.chartT v.val (finalMark D u)) δ) :
    let Z := NumberFieldWindow.placeList D ex (sharedDerivative J)
    let z := finalMark D u
    0 ≤ Z.c z v ∧ Z.d z v ≤ Z.c z v ∧
      (Z.c z v:WithTop ℝ) ≤
        ν (NumberFieldWeights.p v.val) ((J v.val).embedding (NumberFieldWindow.chartT v.val z)) ∧
      (Z.d z v:WithTop ℝ) ≤ ν (NumberFieldWeights.p v.val) δ := by
  let z := finalMark D u
  let Z := NumberFieldWindow.placeList D ex (sharedDerivative J)
  have a : z.1≠0 := by
    simpa [finalPlaceCoordinate,z] using finalPlaceCoordinate_ne_zero hn hx hit D (u,0)
  have b : z.2≠0 := by
    simpa [finalPlaceCoordinate,z] using finalPlaceCoordinate_ne_zero hn hx hit D (u,1)
  have c : z.2-z.1≠0 := by
    simpa [finalPlaceCoordinate,z] using finalPlaceCoordinate_ne_zero hn hx hit D (u,2)
  change 0 ≤ Z.c z v ∧ Z.d z v ≤ Z.c z v ∧ _ ∧ _
  refine ⟨(Q F).markDepth_nonneg v.val z.1 z.2,min_le_left _ _,
    (spectralChart_depth J v.val a b c).ge,?_⟩
  rw [shared_d_matches_spectral J D ex Tame source v a b c δ ok]
  exact min_le_right _ _

end FontaineBridge
end
end StrongRudin.FixedPivot

#print axioms StrongRudin.FixedPivot.ActualPadicChart.clip_jetValue
#print axioms StrongRudin.FixedPivot.ActualPadicChart.clipped_complement
#print axioms StrongRudin.FixedPivot.NumberFieldWindow.odd_spectral_chart_cases
#print axioms StrongRudin.FixedPivot.FontaineBridge.bealFirstCoeff_from_lemma41
#print axioms StrongRudin.FixedPivot.FontaineBridge.shared_d_matches_spectral
#print axioms StrongRudin.FixedPivot.FontaineBridge.shared_spectral_premises_at_finalMark
