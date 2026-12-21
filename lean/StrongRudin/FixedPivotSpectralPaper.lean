import StrongRudin.FixedPivotSharedWindow
import Mathlib.FieldTheory.Minpoly.IsConjRoot

namespace StrongRudin.FixedPivot.SpectralPaper
open Classical Finset Real StrongRudin.SpectralSlice
open scoped NumberField
noncomputable section

/-- All base frequencies in [1,p) have at most the unshifted
active slot, including negative integer Frobenius indices. -/
theorem orderTwo_uniqueSlot {p : ℕ} (p2 : 2≤p) {u : ℝ} (u1 : 1≤u) (up : u<(p:ℝ))
    {s : ℤ} (act : orderTwo ((p:ℝ)^s*u)≠0) : s=0 := by
  have P2 : (2:ℝ)≤p := by exact_mod_cast p2
  have P1 : (1:ℝ)≤p := by linarith only [P2]
  have ppos : 0 < (p:ℝ) := by linarith only [P2]
  have hh : 1 ≤ (p:ℝ)^s*u ∧ (p:ℝ)^s*u < T := by
    by_contra no
    apply act
    exact if_neg no
  by_contra n
  rcases lt_or_gt_of_ne n with h|h
  · have hs : s ≤ -1 := by omega
    have H := zpow_le_zpow_right₀ P1 hs
    rw [zpow_neg_one] at H
    have J := mul_le_mul_of_nonneg_right H (by linarith only [u1] : 0≤u)
    have K : (p:ℝ)⁻¹*u < 1 := by
      rw [inv_mul_eq_div]
      exact (div_lt_one ppos).mpr up
    exact (not_lt_of_ge hh.1) (J.trans_lt K)
  · have hs : (1:ℤ) ≤ s := by omega
    have H := zpow_le_zpow_right₀ P1 hs
    rw [zpow_one] at H
    have J : (p:ℝ) ≤ (p:ℝ)^s*u :=
      H.trans (le_mul_of_one_le_right (zpow_nonneg ppos.le _) u1)
    have K : T ≤ (p:ℝ) := (by norm_num [T] : T ≤ 2).trans P2
    exact (not_lt_of_ge (K.trans J)) hh.2

variable {F : Type*} [Field F] [NumberField F]

def conjugates (r : F) : Finset F := (minpoly ℚ r).aroots F |>.toFinset

theorem mem_conjugates_iff [IsGalois ℚ F] {r a : F} :
    a ∈ conjugates r ↔ ∃ σ : F ≃ₐ[ℚ] F, σ r=a := by
  change a ∈ (minpoly ℚ r).rootSet F ↔ _
  rw [← isConjRoot_iff_mem_minpoly_rootSet (Algebra.IsIntegral.isIntegral (R:=ℚ) r),
    isConjRoot_iff_exists_algEquiv]
  constructor
  · rintro ⟨σ,hm⟩
    exact ⟨σ.symm, by rw [← hm,AlgEquiv.symm_apply_apply]⟩
  · rintro ⟨σ,hm⟩
    exact ⟨σ.symm, by rw [← hm,AlgEquiv.symm_apply_apply]⟩

theorem conjugates_card [IsGalois ℚ F] (r : F) :
    (conjugates r).card = (minpoly ℚ r).natDegree := by
  unfold conjugates
  have sep : (minpoly ℚ r).Separable := Algebra.IsSeparable.isSeparable ℚ r
  have nd := Polynomial.nodup_roots (sep.map (f := algebraMap ℚ F))
  have sp : ((minpoly ℚ r).map (algebraMap ℚ F)).Splits := IsGalois.splits ℚ r
  rw [Polynomial.aroots_def,Multiset.toFinset_card_of_nodup nd,← sp.natDegree_eq_card_roots,
    Polynomial.natDegree_map]

/-- Points of P¹(F) in the affine chart with none as infinity. -/
def rationalFlag (F : Type*) [Field F] (i : Fin 3) : Option F :=
  if i=0 then some 0 else if i=1 then some 1 else none

private theorem rationalFlag_inj : Function.Injective (rationalFlag F) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rationalFlag]

def flagLoad (flags : Fin 3 → ℝ) (L : Option F) : ℝ :=
  ∑ i : Fin 3, if rationalFlag F i=L then flags i else 0

def hasMark (r : F) (L : Option F) : Prop :=
  ∃ a : F, a∈conjugates r ∧ L=some a

def markLoad (r : F) (L : Option F) : ℝ :=
  if hasMark r L then 2*ell/((conjugates r).card:ℝ) else 0

/-- Source §2.1's half-total test at EVERY projective point, not just
the aggregate three targets. Equality is permitted. -/
def ActualStable (flags : Fin 3 → ℝ) (r : F) : Prop :=
  ∀ L : Option F, 2*(flagLoad flags L+markLoad r L) ≤ totalFlagMass flags+2*ell

private theorem flag_not_mark [IsGalois ℚ F] {r : F} (nz : r≠0) (no : r≠1) (i : Fin 3) :
    ¬ hasMark r (rationalFlag F i) := by
  rintro ⟨a,ma,m⟩
  obtain ⟨σ,h⟩ := mem_conjugates_iff.mp ma
  fin_cases i
  · have H : a=0 := by simpa [rationalFlag,eq_comm] using m
    apply nz
    apply σ.injective
    rw [h,H,map_zero]
  · have H : a=1 := by simpa [rationalFlag,eq_comm] using m
    apply no
    apply σ.injective
    rw [h,H,map_one]
  · simp [rationalFlag] at m

theorem stableOneMark_to_actualStable [IsGalois ℚ F] {flags : Fin 3→ℝ} {r : F}
    (fp : ∀ i, 0≤flags i) (nz : r≠0) (no : r≠1)
    (test : StableOneMark flags (minpoly ℚ r).natDegree) : ActualStable flags r := by
  intro L
  by_cases H : ∃ i, rationalFlag F i=L
  · obtain ⟨i,rfl⟩ := H
    rw [markLoad,if_neg (flag_not_mark nz no i),add_zero]
    have h : flagLoad flags (rationalFlag F i)=flags i := by
      unfold flagLoad
      rw [sum_eq_single i]
      · rw [if_pos rfl]
      · intro j _ nj
        rw [if_neg (fun H => nj (rationalFlag_inj H))]
      · intro M
        exact (M (mem_univ i)).elim
    rw [h]
    exact test.1 i
  · have h : flagLoad flags L=0 := by
      unfold flagLoad
      exact sum_eq_zero (fun i _ => if_neg (fun he => H ⟨i,he⟩))
    rw [h,zero_add,markLoad,conjugates_card (F:=F) r]
    split_ifs
    · exact test.2
    · rw [mul_zero]
      exact add_nonneg (sum_nonneg (fun i _ => fp i)) (by norm_num [ell])

end
end StrongRudin.FixedPivot.SpectralPaper

namespace StrongRudin.FixedPivot.SpectralPaper
open Classical Finset Real MeasureTheory StrongRudin.Archimedean StrongRudin.SpectralSlice
open NumberFieldWindow FontaineBridge ActualPadicChart OddHandoff
open scoped NumberField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
abbrev V (F : Type*) [Field F] [NumberField F] := NumberField.FinitePlace F

local instance primeFact (v : V F) : Fact (NumberFieldWeights.p v).Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

def paperMass (v : V F) : ℝ :=
  (Module.finrank (ActualCompletion.pQ v) (ActualCompletion.localF v):ℝ) /
    (Module.finrank ℚ F:ℝ)

def c (v : V F) (z : F×F) : ℝ := (Q F).markDepth v z.1 z.2
def flag (v : V F) (z : F×F) : Fin 3 := (Q F).markFlag v z
def weight (v : V F) (z : F×F) : ℝ := activeWeight (NumberFieldWeights.p v) (c v z)
def localHeight (v : V F) (z : F×F) : ℝ :=
  max ((Q F).normalized v z.1) ((Q F).normalized v z.2)

/-- External local function: the sum of the two ordered source pivots
at one isolated unshifted active slot, shift x. The flag index means
the literal unimodular rows flagAlpha/flagBeta, not a basis change. -/
abbrev SlotRead (F : Type*) [Field F] [NumberField F] :=
  V F → Fin 3 → F → ℝ → ℝ

variable (J : ∀ v : V F, PlaceJet v)

def clip (v : V F) (t : F) (c₀ : ℝ) : ℝ :=
  capCoefficient c₀ (jetValue (NumberFieldWeights.p v) ((J v).representative t))

/-- Uniform Lemma 2.4 at order 2, with actual chart parameter and
valid coefficient in the same fixed-generator convention as J. -/
def Source24 (read : SlotRead F) : Prop :=
  ∀ (v : V F) (i : Fin 3) (t : F) (c₀ x : ℝ),
    t≠0 → ‖(J v).embedding t‖≤1 →
    (J v).isFirst t ((J v).representative t) →
    ν (NumberFieldWeights.p v) ((J v).embedding t) = (c₀:WithTop ℝ) →
    0≤x → read v i t x = I₂ c₀ (clip J v t c₀) x

def paperPivot (read : SlotRead F) (v : V F) (z : F×F) (u : ℝ) : ℝ :=
  read v (flag v z) (chartT v z) (u*weight v z)

def paperGain (read : SlotRead F) (v : V F) (z : F×F) : ℝ :=
  ∫ u in 1..T, paperPivot read v z u/u^2

def paperFlag (U : Set (V F)) [Fintype U] (z : F×F) (i : Fin 3) : ℝ :=
  ∑ v : U with flag v.val z=i, paperMass v.val * weight v.val z

def paperHeight (U : Set (V F)) [Fintype U] (z : F×F) : ℝ :=
  archTuple (fun w : IP F => w.embedding) (fun w => w.mult) z +
    ∑ v : U, paperMass v.val * localHeight v.val z

def Csingle (Γ : ℝ) : ℝ := 2*(-Γ*ell - Flog qfreq - Flog ell)

theorem one_interval_correction (Γ : ℝ) :
    (Csingle Γ + reflectDiff)/2 = ell * correction Γ := by
  have E : ell ≠ 0 := by norm_num [ell]
  unfold Csingle correction
  field_simp
  ring

/-- Order-two one-interval specialization of source Theorem 2.1, with
worst admissible (+) reflection and zero scalar contact. The omitted
places have literally zero weights, gains and height terms.
The metric is the published determinant-one metric of SpectralSlice,
h(flagAlpha i)=S by target_height. No individual mark bound is accepted. -/
def Source21 [IsGalois ℚ F] (read : SlotRead F) (Γ : ℝ) : Prop :=
  ∀ (U : Set (V F)) [Fintype U] (z : F×F),
    z.1≠0 → z.2≠0 → z.2-z.1≠0 →
    (∀ v ∉ U, weight v z=0 ∧ paperGain read v z=0 ∧ localHeight v z=0) →
    ActualStable (paperFlag U z) (z.1/z.2) →
    (∑ v : U, paperMass v.val * (paperGain read v.val z-S*weight v.val z)) ≤
      (2*ell)*paperHeight U z + (Csingle Γ+reflectDiff)/2

theorem clip_coe (v : V F) (t : F) (c₀ : ℝ) :
    ((clip J v t c₀:ℝ):WithTop ℝ) =
      min (c₀:WithTop ℝ) (ν (NumberFieldWeights.p v) ((J v).representative t)) := by
  unfold clip
  exact clip_jetValue _ _ _

private theorem spectral_coeff_ok_at (v : V F) {z : F×F}
    (az : z.1≠0) (bz : z.2≠0) (cz : z.2-z.1≠0) :
    chartT v z≠0 ∧ ‖(J v).embedding (chartT v z)‖≤1 ∧
      (J v).isFirst (chartT v z) ((J v).representative (chartT v z)) := by
  rcases z with ⟨a,b⟩
  have N := chart_parameter_ne_zero v a b az bz cz
  have I := spectralChart_integral J v az bz cz
  exact ⟨N,I,(J v).valid _ N I⟩

private theorem weight_nonneg (v : V F) (z : F×F) : 0≤weight v z := by
  have C := (Q F).markDepth_nonneg v z.1 z.2
  unfold weight activeWeight c
  split <;> positivity

theorem exact_pivot (read : SlotRead F) (L24 : Source24 J read)
    (v : V F) {z : F×F} (az : z.1≠0) (bz : z.2≠0) (cz : z.2-z.1≠0)
    {u : ℝ} (pos : 0≤u) :
    paperPivot read v z u = I₂ (c v z) (clip J v (chartT v z) (c v z)) (u*weight v z) := by
  have ⟨N,I,B⟩ := spectral_coeff_ok_at J v az bz cz
  exact L24 v (flag v z) (chartT v z) (c v z) _ N I B
    (spectralChart_depth J v az bz cz) (mul_nonneg pos (weight_nonneg v z))

theorem off_window_zero (read : SlotRead F) (L24 : Source24 J read)
    (Tame : V F → F → ℕ → Prop) (source : ∀ v, Lemma41At (J v) (Tame v))
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (D : Lifts F n x) (ex : Set ℕ) (u : MarkIndex)
    (h0 : finalPlaceCoordinate D (u,0)≠0) (h1 : finalPlaceCoordinate D (u,1)≠0)
    (h2 : finalPlaceCoordinate D (u,2)≠0)
    (v : V F) (off : v ∉ (Q F).retainedPlaces (finalPlaceCoordinate D) ex)
    (unram : Tame v (chartT v (finalMark D u)) 1) :
    let z := finalMark D u
    weight v z=0 ∧ paperGain read v z=0 ∧ localHeight v z=0 := by
  let z := finalMark D u
  let P := Q F
  let p := NumberFieldWeights.p v
  let t := chartT v z
  have A : z.1≠0 := by simpa [finalPlaceCoordinate,z] using h0
  have B : z.2≠0 := by simpa [finalPlaceCoordinate,z] using h1
  have C : z.2-z.1≠0 := by simpa [finalPlaceCoordinate,z] using h2
  have Z0 : P.normalized v z.1=0 := by
    simpa [finalPlaceCoordinate,z] using P.off_support_log (finalPlaceCoordinate D) ex off (u,0)
  have Z1 : P.normalized v z.2=0 := by
    simpa [finalPlaceCoordinate,z] using P.off_support_log (finalPlaceCoordinate D) ex off (u,1)
  have Z2 : P.normalized v (z.2-z.1)=0 := by
    simpa [finalPlaceCoordinate,z] using P.off_support_log (finalPlaceCoordinate D) ex off (u,2)
  have CZ : c v z=0 := by
    change P.markDepth v z.1 z.2 = 0
    rw [GlobalFinitePlaces.markDepth,Z0,Z1,Z2,max_self,min_self,min_self,sub_self]
  have paperp : 0≤log (p:ℝ) := (P.prime_log_pos v).le
  have WZ : weight v z=0 := by
    unfold weight activeWeight
    rw [CZ,if_neg (fun H => not_lt_of_ge paperp H.2)]
  have ⟨N,I,Ok⟩ := spectral_coeff_ok_at J v A B C
  have NN : (0:WithTop ℝ)≤ν p ((J v).representative t) := by
    have H := (source v).tame t 1 ((J v).representative t) N I (by decide) unram Ok
    simpa using H.2
  have DZ : clip J v t (c v z)=0 := by
    rw [CZ]
    have H := clip_coe J v t (c v z)
    rw [CZ,WithTop.coe_zero,min_eq_left NN] at H
    exact WithTop.coe_inj.mp (H.trans WithTop.coe_zero.symm)
  have RP (f : ℝ) (fp : 0≤f) : paperPivot read v z f = 0 := by
    rw [exact_pivot J read L24 v A B C fp]
    change I₂ (c v z) (clip J v t (c v z)) (f*weight v z)=0
    rw [CZ] at DZ
    rw [CZ,WZ]
    rw [DZ]
    norm_num [I₂]
  refine ⟨WZ,?_,?_⟩
  · unfold paperGain
    rw [← intervalIntegral.integral_zero (a := (1:ℝ)) (b := T)]
    apply intervalIntegral.integral_congr
    rw [Set.uIcc_of_le (by norm_num [T] : (1:ℝ)≤T)]
    intro f hf
    change paperPivot read v z f / f^2 = 0
    rw [RP f (zero_le_one.trans hf.1),zero_div]
  · unfold localHeight
    change max (P.normalized v z.1) (P.normalized v z.2)=0
    rw [Z0,Z1,max_self]

theorem correction_margin {Γ : ℝ} (g : (2392:ℝ)/1000 ≤ Γ) :
    correction Γ ≤ -(7:ℝ)/10 := by
  have H := Real.log_div_le_sum_range_add (x := (1:ℝ)/8) (by norm_num) (by norm_num) 6
  have J := Real.log_div_le_sum_range_add (x := (5:ℝ)/13) (by norm_num) (by norm_num) 12
  rw [show (1+(1:ℝ)/8)/(1-1/8)=9/7 by norm_num] at H
  rw [show (1+(5:ℝ)/13)/(1-5/13)=9/4 by norm_num] at J
  norm_num [Finset.sum_range_succ] at H J
  rw [correction_exact]
  linarith only [H,J,g]

/-- These two conventional scalar bounds suffice. They do not assert
an arbitrary estimate of the spectral correction. -/
theorem source_constant_margin {γ π₀ : ℝ} (eg : (56:ℝ)/100 ≤ γ)
    (pi : (25:ℝ)/8≤π₀) : correction (γ+log (2*π₀)) ≤ -(7:ℝ)/10 := by
  apply correction_margin
  have L := Real.sum_range_le_log_div (x := (21:ℝ)/29) (by norm_num) (by norm_num) 12
  rw [show (1+(21:ℝ)/29)/(1-21/29)=25/4 by norm_num] at L
  norm_num [Finset.sum_range_succ] at L
  have H := Real.log_le_log (by norm_num : (0:ℝ)<25/4) (by linarith only [pi] : (25:ℝ)/4≤2*π₀)
  linarith only [L,H,eg]

/-- The two source theorems use the same actual order-two pivot;
all retained payoff and height data are then computed from that
pivot and the shared normalized coefficient. -/
def markSpectralInput_from_paper [IsGalois ℚ F]
    {q a : ℤ} {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0<x i) (hit : ∀ i, (x i)^2=a+q*n i)
    (D : Lifts F n x) (ex : Set ℕ) [Fintype (WindowPlace D ex)]
    (Tame : V F → F → ℕ → Prop) (source : ∀ v, Lemma41At (J v) (Tame v))
    (read : SlotRead F) (L24 : Source24 J read) (Γ : ℝ) (L21 : Source21 read Γ)
    (gamma : (2392:ℝ)/1000≤Γ)
    (massEq : ∀ v : V F, paperMass v = (Q F).mass v)
    (u : MarkIndex)
    (outside : ∀ v : V F, v ∉ (Q F).retainedPlaces (finalPlaceCoordinate D) ex →
      Tame v (chartT v (finalMark D u)) 1) :
    MarkSpectralInput D ex (sharedDerivative J) u := by
  let der := sharedDerivative J
  let Z := placeList D ex der
  let z := finalMark D u
  let U := (Q F).retainedPlaces (finalPlaceCoordinate D) ex
  have h0 := finalPlaceCoordinate_ne_zero hn hx hit D (u,0)
  have h1 := finalPlaceCoordinate_ne_zero hn hx hit D (u,1)
  have h2 := finalPlaceCoordinate_ne_zero hn hx hit D (u,2)
  have A : z.1≠0 := by simpa [finalPlaceCoordinate,z] using h0
  have B : z.2≠0 := by simpa [finalPlaceCoordinate,z] using h1
  have C : z.2-z.1≠0 := by simpa [finalPlaceCoordinate,z] using h2
  have R0 : z.1/z.2≠0 := div_ne_zero A B
  have R1 : z.1/z.2≠1 := by
    intro E
    apply C
    have H := (div_eq_iff B).mp E
    rw [one_mul] at H
    exact sub_eq_zero.mpr H.symm
  have P (v : U) (t : ℝ) (pt : 0≤t) :
      paperPivot read v.val z t = I₂ (Z.c z v) (Z.d z v) (t*weight v.val z) := by
    have ⟨_,_,K⟩ := spectral_coeff_ok_at J v.val A B C
    have Eq := shared_d_matches_spectral J D ex Tame source v A B C
      ((J v.val).representative (chartT v.val z)) K
    have LD : clip J v.val (chartT v.val z) (c v.val z)=Z.d z v :=
      WithTop.coe_inj.mp ((clip_coe J v.val (chartT v.val z) (c v.val z)).trans Eq.symm)
    rw [exact_pivot J read L24 v.val A B C pt,LD]
    rfl
  refine ⟨fun v => paperPivot read v.val z, Γ, ?_, ?_, ?_, ?_⟩
  · intro v
    have int : IntervalIntegrable (kernelDensity (Z.c z v) (Z.d z v) (weight v.val z))
        volume 1 T := kernel_intervalIntegrable (by norm_num) (by norm_num [T])
    apply IntervalIntegrable.congr _ int
    rw [Set.uIoc_of_le (by norm_num [T] : (1:ℝ)≤T)]
    intro t ht
    change kernelDensity (Z.c z v) (Z.d z v) (weight v.val z) t =
      paperPivot read v.val z t/t^2
    rw [P v t (zero_le_one.trans ht.1.le)]
    rfl
  · change ∀ (v : U) (t : ℝ), t ∈ Set.Ioo 1 T →
      I₂ (Z.c z v) (Z.d z v) (t*weight v.val z) ≤ paperPivot read v.val z t
    intro v t ht
    rw [P v t (zero_le_one.trans ht.1.le)]
  · change StableOneMark (fun i => (5/7)*groupedContact Z.mass Z.p (Z.c z) (Z.flag z) i)
      (minpoly ℚ (z.1/z.2)).natDegree →
      (∑ v : U, (Q F).mass v.val*(paperGain read v.val z-S*weight v.val z)) ≤
        ell*(2*Z.terms.commonHeight (fun w : IP F => w.embedding) (fun w => w.mult)
          (windowMixedLog D ex der) z+correction Γ)
    intro stableTest
    have Fs (i : Fin 3) : paperFlag U z i = (5/7)*groupedContact Z.mass Z.p (Z.c z) (Z.flag z) i := by
      unfold paperFlag groupedContact
      rw [mul_sum]
      apply sum_congr rfl
      intro v _
      change paperMass v.val * activeWeight (Z.p v) (Z.c z v) =
        (5/7)*(Z.mass v * activeContact (Z.p v) (Z.c z v))
      rw [massEq]
      change Z.mass v * activeWeight (Z.p v) (Z.c z v) =
        (5/7)*(Z.mass v * activeContact (Z.p v) (Z.c z v))
      unfold activeWeight activeContact
      split
      all_goals simp_all
      ring
    have Fn (i : Fin 3) : 0≤paperFlag U z i := by
      unfold paperFlag
      apply sum_nonneg
      intro v _
      rw [massEq]
      exact mul_nonneg ((Q F).mass_pos v.val).le (weight_nonneg v.val z)
    have S₀ : StableOneMark (paperFlag U z) (minpoly ℚ (z.1/z.2)).natDegree := by
      rw [show paperFlag U z = fun i => (5/7)*groupedContact Z.mass Z.p (Z.c z) (Z.flag z) i from funext Fs]
      exact stableTest
    have stable := stableOneMark_to_actualStable Fn R0 R1 S₀
    have hp := L21 U z A B C (fun v nv => off_window_zero J read L24 Tame source
      D ex u h0 h1 h2 v nv (outside v nv)) stable
    have H : paperHeight U z = Z.terms.commonHeight (fun w : IP F => w.embedding)
        (fun w => w.mult) (windowMixedLog D ex der) z := by
      rw [commonHeight_eq D ex der u h0 h1 h2]
      simp only [paperHeight,massEq]
      rfl
    simp only [massEq,H,one_interval_correction] at hp
    exact hp.trans_eq (by ring)
  · have H := correction_margin gamma
    norm_num at H ⊢
    exact H

/-- One global ordinary-prime certificate suffices for all actual marks.
Ramified rational primes can be included in ex; p=2 is always retained. -/
def allMarkSpectralInputs_from_paper [IsGalois ℚ F]
    {q a : ℤ} {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0<x i) (hit : ∀ i, (x i)^2=a+q*n i)
    (D : Lifts F n x) (ex : Set ℕ) [Fintype (WindowPlace D ex)]
    (Tame : V F → F → ℕ → Prop) (source : ∀ v, Lemma41At (J v) (Tame v))
    (read : SlotRead F) (L24 : Source24 J read) (Γ : ℝ) (L21 : Source21 read Γ)
    (gamma : (2392:ℝ)/1000≤Γ)
    (massEq : ∀ v : V F, paperMass v = (Q F).mass v)
    (ordinary : ∀ v : V F, NumberFieldWeights.p v≠2 → NumberFieldWeights.p v∉ex →
      ∀ t : F, Tame v t 1) :
    ∀ u, MarkSpectralInput D ex (sharedDerivative J) u := by
  intro u
  apply markSpectralInput_from_paper J hn hx hit D ex Tame source read L24 Γ L21 gamma massEq u
  intro v nv
  obtain ⟨odd,noExceptional⟩ := (Q F).off_support_prime (finalPlaceCoordinate D) ex nv
  exact ordinary v odd noExceptional _

end
end StrongRudin.FixedPivot.SpectralPaper

#print axioms StrongRudin.FixedPivot.SpectralPaper.markSpectralInput_from_paper
#print axioms StrongRudin.FixedPivot.SpectralPaper.source_constant_margin

#print axioms StrongRudin.FixedPivot.SpectralPaper.allMarkSpectralInputs_from_paper
