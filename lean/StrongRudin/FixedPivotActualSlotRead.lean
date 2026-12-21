import StrongRudin.FixedPivotActualBaseSlot
import Mathlib.Topology.Instances.Real.Lemmas

namespace StrongRudin.FixedPivot.FontaineSource
open Classical Real Filter Set FontaineBridge SpectralPaper NumberFieldWindow StrongRudin.Archimedean
open scoped NumberField Topology
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
local instance readPrime (v : V F) : Fact (NumberFieldWeights.p v).Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local instance readPrimeNonunit (v : V F) :
    Fact (¬ IsUnit (NumberFieldWeights.p v : 𝓞_ℂ_[NumberFieldWeights.p v])) :=
  ⟨cpInt_prime_nonunit (NumberFieldWeights.p v)⟩
local notation "p[" v "]" => NumberFieldWeights.p v
local notation "C[" v "]" => actualIntegralPresentation v

private theorem norm_cp_p (v : V F) : ‖(p[v]:CpAt v)‖=(p[v]:ℝ)⁻¹ := by
  exact ActualPadicChart.norm_p p[v]

private theorem source_log_pos (v : V F) : 0<log (p[v]:ℝ) := (Q F).prime_log_pos v

/-- All nonnegative rational multiples of log p are realized in the
actual Cp. Only the half-shift q/2 is subsequently bracketed. -/
theorem exists_shift_value (v : V F) (q : ℚ) (hq : 0≤q) :
    ∃ a : CpAt v, a≠0 ∧ ‖a‖≤1 ∧ -log ‖a‖=(q:ℝ)*log (p[v]:ℝ) := by
  let m := q.num.toNat
  let d := q.den
  let pp := (p[v]:CpAt v)
  have pd : 0 < d := Nat.pos_of_ne_zero q.den_nz
  have Ppos : 0<(p[v]:ℝ) := by exact_mod_cast (GlobalFinitePlaces.rationalPrime_prime v).pos
  have pNe : pp≠0 := by
    change (p[v]:CpAt v)≠0
    exact_mod_cast (GlobalFinitePlaces.rationalPrime_prime v).ne_zero
  obtain ⟨a,E⟩ := IsAlgClosed.exists_pow_nat_eq (pp^m) pd
  have aNe : a≠0 := fun an => (pow_ne_zero _ pNe) (E.symm.trans (by simp [an,pd.ne']))
  have Nv : ‖a‖^d=((p[v]:ℝ)⁻¹)^m := by
    have V := congrArg norm E
    change ‖a^d‖=‖(p[v]:CpAt v)^m‖ at V
    simpa only [norm_pow,norm_cp_p] using V
  have ha : ‖a‖≤1 := (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one pd.ne').mp (by
    rw [Nv,one_pow]
    have pi : (p[v]:ℝ)⁻¹≤1 := inv_le_one_of_one_le₀ (by exact_mod_cast
      (GlobalFinitePlaces.rationalPrime_prime v).one_lt.le)
    exact pow_le_one₀ (inv_nonneg.mpr Ppos.le) pi)
  have func := congrArg log Nv
  rw [log_pow,log_pow,log_inv] at func
  have num : (m:ℝ) = (q.num:ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg (Rat.num_nonneg.mpr hq)
  have DP : (d:ℝ)≠0 := by exact_mod_cast pd.ne'
  refine ⟨a,aNe,ha,?_⟩
  rw [Rat.cast_def,← num,← mul_div_right_comm]
  apply (eq_div_iff DP).mpr
  linarith only [func]

/-- The nonzero positive-half-shift comes from a genuine compatible
root system. The negative half-shift is its inverse in H02. -/
def plusBracket (v : V F) (q : ℚ) (hq : 0≤q) : actualAInf v :=
  let a := (exists_shift_value v (q/2) (by linarith)).choose
  C[v].bracket (rootSystem v a (exists_shift_value v (q/2) (by linarith)).choose_spec.2.1)

theorem plusBracket_eval_ne (v : V F) (q : ℚ) (hq : 0≤q) :
    C[v].theta (plusBracket v q hq)≠0 := by
  unfold plusBracket
  rw [C[v].bracket_eval]
  exact (exists_shift_value v (q/2) (by linarith)).choose_spec.1

theorem plusBracket_log (v : V F) (q : ℚ) (hq : 0≤q) :
    -log ‖C[v].theta (plusBracket v q hq)‖=(q:ℝ)*log (p[v]:ℝ)/2 := by
  unfold plusBracket
  rw [C[v].bracket_eval]
  calc
    _ = ((q/2:ℚ):ℝ)*log (p[v]:ℝ) :=
      (exists_shift_value v (q/2) (by linarith)).choose_spec.2.2
    _ = _ := by push_cast; ring

/-- Every element of the actual H02 with nonzero evaluation is a unit.
The inverse required here is not an inverse in the integral Witt ring. -/
theorem unit_of_thetaH_ne_zero (v : V F) {a : C[v].H02} (an : C[v].thetaH a≠0) :
    IsUnit a := by
  obtain ⟨b,B⟩ := actualThetaH_surjective v ((C[v].thetaH a)⁻¹)
  have h : C[v].thetaH (1-a*b)=0 := by rw [map_sub,map_one,map_mul,B,mul_inv_cancel₀ an,sub_self]
  have sq : (1-a*b)^2=0 := by
    rw [pow_two]
    exact actualThetaH_squareZero v h h
  have U : IsUnit (1-(1-a*b)) := (show IsNilpotent (1-a*b) from ⟨2,sq⟩).isUnit_one_sub
  have W : IsUnit (a*b) := by convert U using 1; ring
  exact isUnit_of_mul_isUnit_left W

def halfUnit (v : V F) (q : ℚ) (hq : 0≤q) : C[v].H02ˣ :=
  (unit_of_thetaH_ne_zero v (show C[v].thetaH (C[v].toH (plusBracket v q hq))≠0 by
    rw [C[v].thetaH_toH]
    exact plusBracket_eval_ne v q hq)).unit

theorem halfUnit_eq (v : V F) (q : ℚ) (hq : 0≤q) :
    (↑(halfUnit v q hq) : C[v].H02)=C[v].toH (plusBracket v q hq) :=
  IsUnit.unit_spec _


theorem halfUnit_inv_log (v : V F) (q : ℚ) (hq : 0≤q) :
    -log ‖C[v].thetaH (↑((halfUnit v q hq)⁻¹):C[v].H02)‖ =
      -(q:ℝ)*log (p[v]:ℝ)/2 := by
  let U := halfUnit v q hq
  have E : C[v].thetaH (↑U : C[v].H02) = C[v].theta (plusBracket v q hq) := by
    change C[v].thetaH (↑(halfUnit v q hq):C[v].H02) = _
    rw [halfUnit_eq,C[v].thetaH_toH]
  have N : C[v].thetaH (↑U:C[v].H02) ≠ 0 := E ▸ plusBracket_eval_ne v q hq
  have H : C[v].thetaH (↑U⁻¹:C[v].H02)*C[v].thetaH (↑U:C[v].H02)=1 := by
    rw [← map_mul,Units.inv_mul,map_one]
  have G := mul_right_cancel₀ N (H.trans (inv_mul_cancel₀ N).symm)
  change -log ‖C[v].thetaH (↑U⁻¹:C[v].H02)‖=_
  rw [G,E,norm_inv,log_inv,neg_neg]
  linarith only [plusBracket_log v q hq]

/-- The projective row normalized in the supplied actual flag chart.
The first coefficient is one in flag coordinates, not in an
unrelated standard coordinate. -/
def flagRow {L : Type*} [CommRing L] (i : Fin 3) (t : L) : L×L :=
  if i=0 then (t,1) else if i=1 then (1-t,1) else (1,t)

/-- Column whose two literal flag readings are X and Y. -/
def flaggedColumn {L : Type*} [CommRing L] (i : Fin 3) (X Y : L) : L×L :=
  if i=0 then (Y,X) else if i=1 then (-Y,X+Y) else (X,Y)

def intDot {L : Type*} [CommRing L] (r : ℤ×ℤ) (y : L×L) : L :=
  (r.1:L)*y.1+(r.2:L)*y.2

theorem flag_readings {L : Type*} [CommRing L] (i : Fin 3) (X Y : L) :
    (intDot (flagAlpha i) (flaggedColumn i X Y),intDot (flagBeta i) (flaggedColumn i X Y)) =
      (X,Y) := by
  fin_cases i <;> simp [flagAlpha,flagBeta,flaggedColumn,intDot]


theorem reconstruct_flaggedColumn {L : Type*} [CommRing L] (i : Fin 3) (y : L×L) :
    flaggedColumn i (intDot (flagAlpha i) y) (intDot (flagBeta i) y)=y := by
  rcases y with ⟨X,Y⟩
  fin_cases i <;> simp [flagAlpha,flagBeta,flaggedColumn,intDot]

theorem flagRow_map {L M : Type*} [CommRing L] [CommRing M] (φ : L →+* M)
    (i : Fin 3) (t : L) :
    (φ (flagRow i t).1,φ (flagRow i t).2)=flagRow i (φ t) := by
  fin_cases i <;> simp [flagRow,map_sub]

theorem flag_row_dot {L : Type*} [CommRing L] (i : Fin 3) (t X Y : L) :
    (flagRow i t).1*(flaggedColumn i X Y).1+
      (flagRow i t).2*(flaggedColumn i X Y).2 = X+t*Y := by
  fin_cases i <;> simp [flagRow,flaggedColumn] <;> ring

/-- Literal row evaluation in H02 on input A_inf × A_inf, after
substitution of the flag-coordinate lattice of source (2.1).
The same bracket unit is inverted for the negative shift. -/
def slotValue (v : V F) (t : F) (q : ℚ) (hq : 0≤q)
    (a b : actualAInf v) : C[v].H02 :=
  ↑(halfUnit v q hq)*C[v].toH a +
    (actualBaseSlot v).lift t*(↑((halfUnit v q hq)⁻¹):C[v].H02)*C[v].toH b

/-- The slot uses the literal α_v and β_v from the projective chart;
the flag index disappears only after the actual unimodular change. -/
theorem slotValue_flag_row (v : V F) (t : F) (i : Fin 3) (q : ℚ) (hq : 0≤q)
    (a b : actualAInf v) :
    let r := flagRow i ((actualBaseSlot v).lift t)
    let y := flaggedColumn i (↑(halfUnit v q hq)*C[v].toH a)
      ((↑((halfUnit v q hq)⁻¹):C[v].H02)*C[v].toH b)
    r.1*y.1+r.2*y.2=slotValue v t q hq a b := by
  dsimp only
  rw [flag_row_dot]
  unfold slotValue
  ring

/-- The order-one outputs of the literal new-layer map. Nonzero
values are recorded in the source ν=−log‖·‖ units. -/
def layer0Values (v : V F) (t : F) (q : ℚ) (hq : 0≤q) : Set ℝ :=
  {z | ∃ a b : actualAInf v,
    C[v].thetaH (slotValue v t q hq a b) ≠ 0 ∧
    z = -log ‖C[v].thetaH (slotValue v t q hq a b)‖}

/-- Layer one is read only after layer zero vanishes. The quotient is
witnessed in H02 and its evaluation uniquely determined. -/
def layer1Values (v : V F) (t : F) (q : ℚ) (hq : 0≤q) : Set ℝ :=
  {z | ∃ (a b : actualAInf v) (quot : C[v].H02),
    slotValue v t q hq a b=C[v].toH C[v].xi*quot ∧
    C[v].thetaH quot≠0 ∧ z=-log ‖C[v].thetaH quot‖}

/-- Divisibility by ξ in H02 is exactly the first-layer kernel. -/
theorem thetaH_zero_iff_xi_dvd (v : V F) (u : C[v].H02) :
    C[v].thetaH u=0 ↔ ∃ z, u=C[v].toH C[v].xi*z := by
  constructor
  · intro h
    obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective u
    rw [C[v].thetaH_mk] at h
    have H : a ∈ RingHom.ker C[v].thetaInv := h
    rw [actualThetaInv_kernel,Ideal.mem_span_singleton] at H
    obtain ⟨d,D⟩ := H
    exact ⟨Ideal.Quotient.mk C[v].ideal2 d,by rw [D,map_mul]; rfl⟩
  · rintro ⟨z,rfl⟩
    rw [map_mul,C[v].thetaH_toH,C[v].theta_xi,zero_mul]

theorem evaluated_quot_unique (v : V F) {w z : C[v].H02}
    (h : C[v].toH C[v].xi*w=C[v].toH C[v].xi*z) :
    C[v].thetaH w=C[v].thetaH z :=
  C[v].thetaH_of_xi_mul_eq (actualXiInv_regular v) h

/-- Order one is the first literal pivot. Order two is the sum of
the two literal sequential pivots, not defined by the kernel formula. -/
def rationalSlotRead (v : V F) (t : F) (q : ℚ) (hq : 0≤q) : ℝ :=
  sInf (layer0Values v t q hq)+sInf (layer1Values v t q hq)


/-- Both actual nonzero output ranges already have concrete columns.
Attainment of the minima, not just nonemptiness, is the source
Lemma 2.2 condition carried into rational Lemma 2.4 below. -/
theorem layers_nonempty (v : V F) (t : F) (q : ℚ) (hq : 0≤q) :
    (layer0Values v t q hq).Nonempty ∧ (layer1Values v t q hq).Nonempty := by
  let U := (↑(halfUnit v q hq):C[v].H02)
  have un : C[v].thetaH U≠0 := by
    change C[v].thetaH (↑(halfUnit v q hq):C[v].H02)≠0
    rw [halfUnit_eq,C[v].thetaH_toH]
    exact plusBracket_eval_ne v q hq
  have E0 : slotValue v t q hq 1 0=U := by simp [U,slotValue]
  have E1 : slotValue v t q hq C[v].xi 0=C[v].toH C[v].xi*U := by
    simp [U,slotValue,mul_comm]
  exact ⟨⟨-log ‖C[v].thetaH U‖,1,0,E0.symm ▸ un,by rw [E0]⟩,
    ⟨-log ‖C[v].thetaH U‖,C[v].xi,0,U,E1,un,rfl⟩⟩

private theorem flagRow_entries {L : Type*} [CommRing L] (i : Fin 3) (t : L) :
    flagRow i t=((flagAlpha i).1+t*(flagBeta i).1,
      (flagAlpha i).2+t*(flagBeta i).2) := by
  fin_cases i <;> simp [flagRow,flagAlpha,flagBeta,sub_eq_add_neg]

/-- The selected projective point is exactly the literal base-slot
row, up to its nonzero chart scale. -/
theorem actual_chart_flagRow (v : V F) (z : F×F)
    (a : z.1≠0) (b : z.2≠0) :
    let r := flagRow (flag v z) (chartT v z)
    let k := chartScale v z
    k≠0 ∧ z=(k*r.1,k*r.2) := by
  rcases z with ⟨x,y⟩
  let z : F×F := (x,y)
  let t := chartT v z
  let i := flag v z
  let k := chartScale v z
  change k≠0 ∧ z=(k*(flagRow i t).1,k*(flagRow i t).2)
  have nz : k≠0 := by
    unfold k chartScale
    split <;> assumption
  refine ⟨nz,?_⟩
  have E := chart_row v x y a b
  change x=k*((flagAlpha i).1+t*(flagBeta i).1) ∧
    y=k*((flagAlpha i).2+t*(flagBeta i).2) at E
  rw [flagRow_entries]
  exact Prod.ext E.1 E.2


/-- The selected algebraic row is primitive at v. For every flag
one coordinate equals 1, and the remaining coordinates are integral. -/
theorem flagRow_primitive (v : V F) (i : Fin 3) (t : F)
    (I : ‖ActualCompletion.inducingEmbedding v t‖≤1) :
    let r := flagRow i t
    max ‖ActualCompletion.inducingEmbedding v r.1‖
        ‖ActualCompletion.inducingEmbedding v r.2‖=1 := by
  let e := ActualCompletion.inducingEmbedding v
  have K : ‖(1:CpAt v)-e t‖≤1 := calc
    ‖(1:CpAt v)-e t‖ ≤ max ‖(1:CpAt v)‖ ‖-(e t)‖ :=
      by simpa only [sub_eq_add_neg] using PadicComplex.isNonarchimedean p[v] (1:CpAt v) (-(e t))
    _ ≤ 1 := by rw [norm_neg,norm_one]; exact max_le le_rfl I
  change max ‖e (flagRow i t).1‖ ‖e (flagRow i t).2‖=1
  by_cases h : i=0
  · simp only [flagRow,if_pos h,map_one,norm_one]
    exact max_eq_right I
  · by_cases j : i=1
    · simp only [flagRow,if_neg h,if_pos j,map_sub,map_one,norm_one]
      exact max_eq_right K
    · simp only [flagRow,if_neg h,if_neg j,map_one,norm_one]
      exact max_eq_left I

private def approach (v : V F) (x : ℝ) : ℕ → ℚ :=
  (Real.exists_seq_rat_strictAnti_tendsto (max x 0/log (p[v]:ℝ))).choose

private theorem approach_pos (v : V F) (x : ℝ) (n : ℕ) : 0 ≤ approach v x n := by
  have H := (Real.exists_seq_rat_strictAnti_tendsto (max x 0/log (p[v]:ℝ))).choose_spec.2.1 n
  have E : 0≤max x 0/log (p[v]:ℝ) :=
    div_nonneg (le_max_right _ _) (source_log_pos v).le
  have K : 0 ≤ (approach v x n : ℝ) := E.trans H.le
  exact_mod_cast K

private theorem approach_scaled_tendsto (v : V F) {x : ℝ} (hx : 0≤x) :
    Tendsto (fun n => (approach v x n:ℝ)*log (p[v]:ℝ)) atTop (𝓝 x) := by
  have H := (Real.exists_seq_rat_strictAnti_tendsto (max x 0/log (p[v]:ℝ))).choose_spec.2.2
  have R := H.mul tendsto_const_nhds (b := log (p[v]:ℝ))
  have E : max x 0/log (p[v]:ℝ)*log (p[v]:ℝ)=x := by
    rw [max_eq_left hx,div_mul_cancel₀ _ (source_log_pos v).ne']
  have U : Tendsto (fun n => (approach v x n:ℝ)*log (p[v]:ℝ))
      atTop (𝓝 (max x 0/log (p[v]:ℝ)*log (p[v]:ℝ))) := R
  rwa [E] at U

/-- Canonical real reader: limit of the actual rational lattice
readings at scaled rational shifts tending to x from above.
Only x≥0 is used by source §2.1 (nonnegative weight and u≥1). -/
def actualSlotRead : SlotRead F :=
  fun v _ t x => atTop.limUnder (fun n =>
    rationalSlotRead v t (approach v x n) (approach_pos v x n))

/-- If the rational sums admit a continuous extension, evaluation of
this canonical limit agrees with it. This also pins the source's
choice-independent continuation; no extension can be chosen freely. -/
theorem actualSlotRead_eq_of_extension (v : V F) (t : F) (i : Fin 3)
    {f : ℝ → ℝ} (H : ContinuousOn f (Ici 0))
    (E : ∀ (q : ℚ) (hq : 0≤q), rationalSlotRead v t q hq=f ((q:ℝ)*log (p[v]:ℝ)))
    {x : ℝ} (hx : 0≤x) :
    actualSlotRead v i t x=f x := by
  have Qx : x∈Ici (0:ℝ) := hx
  have A : Tendsto (fun n => (approach v x n:ℝ)*log (p[v]:ℝ))
      atTop (𝓝[Ici 0] x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨approach_scaled_tendsto v hx,Eventually.of_forall ?_⟩
    intro n
    exact mul_nonneg (by exact_mod_cast approach_pos v x n) (source_log_pos v).le
  have B := (H x Qx).tendsto.comp A
  have Eq : (fun n => rationalSlotRead v t (approach v x n) (approach_pos v x n)) =
      f ∘ (fun n => (approach v x n:ℝ)*log (p[v]:ℝ)) := by
    funext n
    exact E _ _
  unfold actualSlotRead
  rw [Eq]
  exact B.limUnder_eq

/-- Source Lemma 2.4 in the rational shift value group, with the
actual attained minima of Lemma 2.2. The two sets are the literal
successive layer maps, not an anonymous reader or a chosen inequality.
The notation q here gives physical shift q*log p. -/
def RationalSlotSource24 : Prop :=
  ∀ (v : V F) (t : F) (δ : CpAt v) (depth : ℝ) (q : ℚ) (hq : 0≤q),
    t≠0 → ‖ActualCompletion.inducingEmbedding v t‖≤1 →
    (actualBaseSlot v).IsFirst t δ →
    ActualPadicChart.ν p[v] (ActualCompletion.inducingEmbedding v t)=(depth:WithTop ℝ) →
    ∃ r0 r1 : ℝ, IsLeast (layer0Values v t q hq) r0 ∧
      IsLeast (layer1Values v t q hq) r1 ∧
      r0+r1=StrongRudin.SpectralSlice.I₂ depth
        (OddHandoff.capCoefficient depth (ActualPadicChart.jetValue p[v] δ))
        ((q:ℝ)*log (p[v]:ℝ))

theorem RationalSlotSource24.toIsolated (P : RationalSlotSource24 (F:=F)) :
    isolatedSource (fun v : V F => actualBaseSlot v) actualSlotRead := by
  intro v i t δ depth shift tn hi J D sp
  let clip := OddHandoff.capCoefficient depth (ActualPadicChart.jetValue p[v] δ)
  let g : ℝ → ℝ := StrongRudin.SpectralSlice.I₂ depth clip
  have C : Continuous g := by
    unfold g StrongRudin.SpectralSlice.I₂
    exact continuous_id.min (continuous_const.min (continuous_const.sub continuous_id))
  apply actualSlotRead_eq_of_extension v t i C.continuousOn _ sp
  intro q hq
  obtain ⟨r0,r1,h0,h1,sum⟩ := P v t δ depth q hq tn hi J D
  unfold rationalSlotRead
  rw [h0.csInf_eq,h1.csInf_eq]
  exact sum

/-- The exact final ingress fixes the reader in both external spectral
statements. The actual ring, chosen coefficient ξ, rational chart,
weight, and full canonical finite window are shared. -/
theorem sourceInputs_with_literal_reader [IsGalois ℚ F]
    (T : ∀ (v : V F) (t : F) (e : ℕ) (δ : CpAt v),
      t≠0 → ‖ActualCompletion.inducingEmbedding v t‖≤1 → 0<e →
      ActualCompletion.TameInCp v t e → (actualBaseSlot v).IsFirst t δ →
      (((-log ‖ActualCompletion.inducingEmbedding v t‖)-log (p[v]:ℝ):ℝ):WithTop ℝ)
        ≤ ActualPadicChart.ν p[v] δ ∧
      ((((e:ℝ)⁻¹-1)*log (p[v]:ℝ):ℝ):WithTop ℝ) ≤ ActualPadicChart.ν p[v] δ)
    (local24 : RationalSlotSource24 (F:=F))
    (global21 : Source21 (actualSlotRead (F:=F)) (Real.eulerMascheroniConstant+log (2*Real.pi))) :
    ActualSourceInputs (actualSlotRead (F:=F)) :=
  ⟨T,local24.toIsolated,global21⟩


/-- The canonical place window takes this specific fixed reader,
with no separate per-mark input or arbitrary pivot oracle. -/
def literalReader_Rspec [IsGalois ℚ F]
    (src : ActualSourceInputs (actualSlotRead (F:=F)))
    {q a : ℤ} {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0<x i) (hit : ∀ i, (x i)^2=a+q*n i)
    (D : Lifts F n x) :
    letI := canonicalWindowFintype hn hx hit D
    ∀ u, MarkSpectralInput D ↑(canonicalExtra D)
      (sharedDerivative (fun w => (actualBaseSlot w).coeffChoices.placeJet)) u :=
  src.canonical.inputs hn hx hit D

end
end StrongRudin.FixedPivot.FontaineSource

#print axioms StrongRudin.FixedPivot.FontaineSource.actualSlotRead
#print axioms StrongRudin.FixedPivot.FontaineSource.RationalSlotSource24.toIsolated
#print axioms StrongRudin.FixedPivot.FontaineSource.sourceInputs_with_literal_reader

#print axioms StrongRudin.FixedPivot.FontaineSource.literalReader_Rspec
