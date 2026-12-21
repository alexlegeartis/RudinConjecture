import StrongRudin.FixedPivotOddLocalJetAssembly

namespace StrongRudin.FixedPivot.OddHandoff
open Real StrongRudin.Archimedean RealOrder
open scoped NumberField
noncomputable section
variable {F : Type*} [Field F] [CharZero F]
variable {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

def projectiveRatio (z : F×F) : F := z.1/z.2
def phiRatio (t : F) : F := 2*(t^2+1)/(t+1)^2

def phaseFirst (D : Lifts F n x) (u : PivotChoice) (k i : Fin 4) : F :=
  phaseS D.j (phaseS D.j (D.s (liftIndex u)) k) i

def firstLeafPair (D : Lifts F n x) (u : PivotChoice) (k i : Fin 4) : F×F :=
  stepPair (D.r (liftIndex u)) (phaseFirst D u k i)

def phaseLast (D : Lifts F n x) (u : PivotChoice) (k i m j : Fin 4) : F :=
  phaseS D.j (phaseS D.j (D.s' (liftIndex u) (phaseFirst D u k i)) m) j

def firstLeafRatio (D : Lifts F n x) (u : PivotChoice) (k i : Fin 4) : F :=
  D.r (liftIndex u)/phaseFirst D u k i

def lastLeafRatio (D : Lifts F n x) (u : PivotChoice) (k i m j : Fin 4) : F :=
  D.r' (liftIndex u) (phaseFirst D u k i)/phaseLast D u k i m j

omit [CharZero F] in
theorem phaseFirst_pow (D : Lifts F n x) (u : PivotChoice) (k i : Fin 4) :
    (phaseFirst D u k i)^4=(initialPairAt D u).2 := by
  unfold phaseFirst initialPairAt
  rw [phase_pow D.j_sq,phase_pow D.j_sq,D.s_pow]

omit [CharZero F] in
theorem phaseLast_pow (D : Lifts F n x) (u : PivotChoice) (k i m j : Fin 4) :
    (phaseLast D u k i m j)^4=(firstLeafPair D u k i).2 := by
  unfold phaseLast firstLeafPair
  rw [phase_pow D.j_sq,phase_pow D.j_sq,D.s'_pow _ _ (phaseFirst_pow D u k i)]

omit [CharZero F] in
theorem leafPair_eq_step (D : Lifts F n x) (u : PivotChoice) (k : Fin 4)
    (m : Fin 4 → Fin 4) (i j : Fin 4) :
    leafPair D u k m i j =
      stepPair (D.r' (liftIndex u) (phaseFirst D u k i)) (phaseLast D u k i (m i) j) := rfl

omit [CharZero F] in
/-- This rebased physical leaf is in the exact common mark stock.
This is membership, not an identification of its two phase indices
with the unre-based enumeration. -/
theorem selected_leaf_is_finalMark (D : Lifts F n x) (u : PivotChoice) (k : Fin 4)
    (m : Fin 4 → Fin 4) (i j : Fin 4) :
    ∃ a : MarkIndex, finalMark D a=leafPair D u k m i j :=
  finalMark_cover D u (phaseFirst_pow D u k i) (phaseLast_pow D u k i (m i) j)

private theorem stepNZ_of_ne_fourth {r s : F} (h : r^4≠s^4) :
    (stepPair r s).1≠0 ∧ (stepPair r s).2≠0 ∧
      (stepPair r s).2-(stepPair r s).1≠0 := by
  have R : r^2+s^2≠0 := by
    intro e
    apply h
    have E : r^2=-(s^2) := eq_neg_of_add_eq_zero_left e
    calc
      r^4 = (r^2)^2 := by ring
      _ = (-(s^2))^2 := by rw [E]
      _ = s^4 := by ring
  have A : r+s≠0 := by
    intro e
    apply h
    rw [eq_neg_of_add_eq_zero_left e,neg_pow]
    norm_num
  have B : r-s≠0 := sub_ne_zero.mpr (fun e => h (congrArg (·^4) e))
  refine ⟨mul_ne_zero (by norm_num) R,pow_ne_zero _ A,?_⟩
  rw [show (stepPair r s).2-(stepPair r s).1=-(r-s)^2 by unfold stepPair; ring]
  exact neg_ne_zero.mpr (pow_ne_zero _ B)

omit [CharZero F] in
private theorem root_ne_of_pow_ne {t a : F} (E : t^4=a) (h : a≠0) : t≠0 := by
  rintro rfl
  simp at E
  exact h E.symm

/-- Literal two-step equations. The tower can adjoin the selected
ratios alone, not either separate homogeneous fourth root. -/
theorem selected_leaf_ratio_equations (D : Lifts F n x) (u : PivotChoice)
    (start : (initialPairAt D u).1≠0 ∧ (initialPairAt D u).2≠0 ∧
      (initialPairAt D u).1≠(initialPairAt D u).2)
    (k : Fin 4) (m : Fin 4 → Fin 4) (i j : Fin 4) :
    let z₀ := projectiveRatio (initialPairAt D u)
    let z₁ := projectiveRatio (firstLeafPair D u k i)
    let z₂ := projectiveRatio (leafPair D u k m i j)
    let t₁ := firstLeafRatio D u k i
    let t₂ := lastLeafRatio D u k i (m i) j
    t₁≠0 ∧ t₂≠0 ∧ t₁^4=z₀ ∧ z₁=phiRatio t₁ ∧ t₂^4=z₁ ∧ z₂=phiRatio t₂ := by
  let r := D.r (liftIndex u)
  let s := phaseFirst D u k i
  let R := D.r' (liftIndex u) s
  let S := phaseLast D u k i (m i) j
  have rp : r^4=(initialPairAt D u).1 := D.r_pow _
  have sp : s^4=(initialPairAt D u).2 := phaseFirst_pow D u k i
  have ne : r^4≠s^4 := by rw [rp,sp]; exact start.2.2
  have f0 := stepNZ_of_ne_fourth ne
  have Rp : R^4=(firstLeafPair D u k i).1 := D.r'_pow _ _ sp
  have Sp : S^4=(firstLeafPair D u k i).2 := phaseLast_pow D u k i (m i) j
  have NE : R^4≠S^4 := by
    rw [Rp,Sp]
    exact (sub_ne_zero.mp f0.2.2).symm
  have f1 := stepNZ_of_ne_fourth NE
  have sn := root_ne_of_pow_ne sp start.2.1
  have Sn := root_ne_of_pow_ne Sp f0.2.1
  have rs : r+s≠0 := fun e => f0.2.1 (show (r+s)^2=0 by rw [e]; norm_num)
  have RS : R+S≠0 := fun e => f1.2.1 (show (R+S)^2=0 by rw [e]; norm_num)
  change r/s≠0 ∧ R/S≠0 ∧ (r/s)^4=projectiveRatio (initialPairAt D u) ∧
    projectiveRatio (stepPair r s)=phiRatio (r/s) ∧
    (R/S)^4=projectiveRatio (firstLeafPair D u k i) ∧
    projectiveRatio (stepPair R S)=phiRatio (R/S)
  exact ⟨div_ne_zero (root_ne_of_pow_ne rp start.1) sn,
    div_ne_zero (root_ne_of_pow_ne Rp f0.1) Sn, ratio_fourth rp sp,
    stepPair_ratio sn rs,ratio_fourth Rp Sp,stepPair_ratio Sn RS⟩

/-- A nonordinary child implies the parent fourth-power pair has tag
one. This follows from the proved unmarked-phases theorem and does
not assume the arbitrary chosen phase list starts at the close root. -/
theorem RealOrder.parent_one_of_marked_step (V : RealOrder F)
    {j r s : F} (hj : j^2=-1) (hr : r≠0) (hs : s≠0) (ne : r^4≠s^4)
    (marked : V.localFlag (stepPair r s) ≠ .ordinary) :
    V.ν r=V.ν s ∧ 4*V.ν s<V.ν (r^4-s^4) ∧ V.localFlag (r^4,s^4)=.one := by
  have ac : ¬(V.ν r ≠ V.ν s ∨ V.ν (r^4-s^4)≤4*V.ν s) := by
    intro H
    have t := congrArg Prod.fst (V.unmarked_phases hj hr hs ne H 0)
    exact marked (by simpa [phaseS,RealOrder.labelDepth] using t)
  have eq : V.ν r=V.ν s := by by_contra h; exact ac (Or.inl h)
  have gt : 4*V.ν s<V.ν (r^4-s^4) := lt_of_not_ge (fun h => ac (Or.inr h))
  refine ⟨eq,gt,?_⟩
  have mn : V.ν (s^4-r^4)=V.ν (r^4-s^4) := by
    rw [show s^4-r^4= -(r^4-s^4) by ring,V.neg]
  simp [RealOrder.localFlag,RealOrder.values,RealOrder.tag3,V.power hr 4,
    V.power hs 4,mn,eq,gt]

/-- Tag one at the unrotated child pins the actual close first
denominator. Merely knowing some marked phase exists is insufficient. -/
theorem RealOrder.close_of_child_one (V : RealOrder F)
    {j r s : F} (hj : j^2=-1) (hr : r≠0) (hs : s≠0) (ne : r^4≠s^4)
    (one : V.localFlag (stepPair r s)=.one) : V.ν s<V.ν (r-s) := by
  have EQ := (V.parent_one_of_marked_step hj hr hs ne (by rw [one]; decide)).1
  have NZ : r+s≠0 := by
    intro e
    apply ne
    rw [eq_neg_of_add_eq_zero_left e,neg_pow]
    norm_num
  have lower := V.tri NZ
  rw [EQ,min_self] at lower
  unfold RealOrder.localFlag at one
  rw [V.step_values hj ne] at one
  let a := V.ν (r-j*s)+V.ν (r-(-(j*s)))
  let b := 2*V.ν (r-(-s))
  let c := 2*V.ν (r-s)
  change tag3 a b c=.one at one
  have h₁ : ¬ b<a := by intro h; simp [tag3,h] at one
  have h₂ : ¬ a<b := by intro h; simp [tag3,h₁,h] at one
  have E : a=b := le_antisymm (le_of_not_gt h₁) (le_of_not_gt h₂)
  have lt : a<c := by by_contra h; simp [tag3,h₁,h₂,h] at one
  rw [E] at lt
  change 2*V.ν (r-(-s)) < 2*V.ν (r-s) at lt
  rw [sub_neg_eq_add] at lt
  linarith only [lt,lower]

omit [CharZero F] in
private theorem parent_depth_when_active (V : RealOrder F) {r s : F}
    (hr : r≠0) (hs : s≠0) (eq : V.ν r=V.ν s)
    (gt : 4*V.ν s<V.ν (r^4-s^4)) :
    V.labelDepth (r^4,s^4)=(.one,V.ν (r^4-s^4)-4*V.ν s) := by
  have E : V.ν (s^4-r^4)=V.ν (r^4-s^4) := by
    rw [show s^4-r^4= -(r^4-s^4) by ring,V.neg]
  unfold labelDepth localFlag localWidth values
  simp [tag3,width3,V.power hr 4,V.power hs 4,E,eq,gt,max_eq_right gt.le,min_eq_left gt.le]

/-- Any rebasing satisfying the final-profile condition in
TameRatioWitness also has the correct intermediate tag and depth.
In the initially-one case the [0,0] actual final mark pins its unique
close first phase at i=0, instead of assuming an existential rebase. -/
theorem firstProfile_of_finalProfile (D : Lifts F n x) (u : PivotChoice)
    (V : RealOrder F)
    (start : (initialPairAt D u).1≠0 ∧ (initialPairAt D u).2≠0 ∧
      (initialPairAt D u).1≠(initialPairAt D u).2)
    (k : Fin 4) (m : Fin 4 → Fin 4)
    (profile : ∀ i j, V.labelDepth (leafPair D u k m i j) =
      (pathFlag (actualTag D V u) i j,pathWidth (actualTag D V u) (actualWidth D V u) i j)) :
    ∀ i, V.labelDepth (firstLeafPair D u k i) =
        successor (V.labelDepth (initialPairAt D u)) i := by
  intro i
  let r := D.r (liftIndex u)
  let s := phaseS D.j (D.s (liftIndex u)) k
  have rp : r^4=(initialPairAt D u).1 := D.r_pow _
  have sp : s^4=(initialPairAt D u).2 := (phase_pow D.j_sq k).trans (D.s_pow _)
  have rr := root_ne_of_pow_ne rp start.1
  have ss := root_ne_of_pow_ne sp start.2.1
  have ne : r^4≠s^4 := by rw [rp,sp]; exact start.2.2
  change V.labelDepth (stepPair r (phaseS D.j s i)) =
    successor (V.labelDepth (initialPairAt D u)) i
  by_cases h : actualTag D V u=.one
  · have mark : V.localFlag (leafPair D u k m 0 0) ≠ .ordinary := by
      have hh : V.localFlag (leafPair D u k m 0 0)=pathFlag (actualTag D V u) 0 0 :=
        congrArg Prod.fst (profile 0 0)
      rw [hh,h]
      decide
    let r₂ := D.r' (liftIndex u) (phaseFirst D u k 0)
    let s₂ := phaseLast D u k 0 (m 0) 0
    have rp₂ : r₂^4=(firstLeafPair D u k 0).1 :=
      D.r'_pow _ _ (phaseFirst_pow D u k 0)
    have sp₂ : s₂^4=(firstLeafPair D u k 0).2 := phaseLast_pow D u k 0 (m 0) 0
    have aux : firstLeafPair D u k 0=stepPair r s := by
      simp [firstLeafPair,phaseFirst,phaseS,r,s]
    have nz := stepNZ_of_ne_fourth ne
    have R₂ := root_ne_of_pow_ne rp₂ (aux.symm ▸ nz.1)
    have S₂ := root_ne_of_pow_ne sp₂ (aux.symm ▸ nz.2.1)
    have N₂ : r₂^4≠s₂^4 := by rw [rp₂,sp₂,aux]; exact (sub_ne_zero.mp nz.2.2).symm
    have par := (V.parent_one_of_marked_step D.j_sq R₂ S₂ N₂
      (show V.localFlag (stepPair r₂ s₂) ≠ .ordinary from mark)).2.2
    have one : V.localFlag (stepPair r s)=.one := by
      rw [rp₂,sp₂] at par
      rwa [show ((firstLeafPair D u k 0).1,(firstLeafPair D u k 0).2)=
        firstLeafPair D u k 0 from Prod.eta _,aux] at par
    have close := V.close_of_child_one D.j_sq rr ss ne one
    have active := V.parent_one_of_marked_step D.j_sq rr ss ne (by rw [one]; decide)
    have dep := parent_depth_when_active V rr ss active.1 active.2.1
    have W : V.ν (r-s)-V.ν s=V.ν (r^4-s^4)-4*V.ν s := by
      have e := (V.aligned_orders D.j_sq ss ne close).2.2.2
      linarith only [e]
    have H := V.aligned_phases D.j_sq ss ne close i
    change V.labelDepth (stepPair r (phaseS D.j s i)) =
      ![(OddCharge.Label.one,2*(V.ν (r-s)-V.ν s)),(.pole,2*(V.ν (r-s)-V.ν s)),
         (.zero,V.ν (r-s)-V.ν s),(.zero,V.ν (r-s)-V.ν s)] i at H
    rw [W] at H
    have pair : (r^4,s^4)=initialPairAt D u := Prod.ext rp sp
    rw [← pair,dep,successor,if_pos rfl]
    exact H
  · have inactive : V.ν r≠V.ν s ∨ V.ν (r^4-s^4)≤4*V.ν s := by
      by_contra! E
      have p := congrArg Prod.fst (parent_depth_when_active V rr ss E.1 E.2)
      rw [rp,sp] at p
      exact h (by simpa [actualTag,labelDepth] using p)
    have h' : (V.labelDepth (initialPairAt D u)).1 ≠ .one := h
    rw [successor,if_neg h']
    exact V.unmarked_phases D.j_sq rr ss ne inactive i


omit [CharZero F] in
theorem RealOrder.projectiveRatio_nu (V : RealOrder F) {z : F×F}
    (ha : z.1≠0) (hb : z.2≠0) :
    V.ν (projectiveRatio z)=V.ν z.1-V.ν z.2 := by
  have mul := V.mul (a:=z.1/z.2) (b:=z.2) (div_ne_zero ha hb) hb
  rw [div_mul_cancel₀ _ hb] at mul
  change V.ν (z.1/z.2)=_
  linarith only [mul]

omit [CharZero F] in
/-- Zero and pole charge the absolute normalized width; one and
ordinary are unit radicands regardless of the positive width at one. -/
theorem RealOrder.abs_projectiveRatio_nu (V : RealOrder F) {z : F×F}
    (ha : z.1≠0) (hb : z.2≠0) (hc : z.2-z.1≠0) :
    |V.ν (projectiveRatio z)| =
      if V.localFlag z=.zero ∨ V.localFlag z=.pole then V.localWidth z else 0 := by
  have L := V.projectiveRatio_nu ha hb
  have U := actual_flag_argument_order V ha hb hc
  let a := V.ν z.1
  let b := V.ν z.2
  change V.ν (projectiveRatio z)=a-b at L
  by_cases h : b<a
  · have g : V.localFlag z=.zero := by
      change tag3 a b (V.ν (z.2-z.1))=.zero
      simp [tag3,h]
    rw [g,flagArgument] at U
    rw [g,if_pos (Or.inl rfl),L,abs_of_nonneg (sub_nonneg.mpr h.le)]
    exact L.symm.trans U
  · by_cases hh : a<b
    · have g : V.localFlag z=.pole := by
        change tag3 a b (V.ν (z.2-z.1))=.pole
        simp [tag3,h,hh]
      rw [g,flagArgument] at U
      have T := V.projectiveRatio_nu (z:=(z.2,z.1)) hb ha
      change V.ν (z.2/z.1)=b-a at T
      rw [g,if_pos (Or.inr rfl),L,abs_of_nonpos (sub_nonpos.mpr hh.le)]
      linarith only [T,U]
    · have eq : a=b := le_antisymm (le_of_not_gt h) (le_of_not_gt hh)
      have g : ¬(V.localFlag z=.zero ∨ V.localFlag z=.pole) := by
        change ¬(tag3 a b (V.ν (z.2-z.1))=.zero ∨ tag3 a b (V.ν (z.2-z.1))=.pole)
        simp only [tag3,if_neg h,if_neg hh]
        split <;> decide
      rw [if_neg g,L,eq,sub_self,abs_zero]

/-- Integral width of the intermediate model. Its tag is the
first coordinate of successor. -/
def intermediateWidth (l : OddCharge.Label) (w : ℕ) (i : Fin 4) : ℕ :=
  if l=.one then (![2,2,1,1] i)*w else 0

theorem successor_nat (l : OddCharge.Label) (w : ℕ) (i : Fin 4) :
    (successor (l,(w:ℝ)) i).2 = ((intermediateWidth l w i : ℕ):ℝ) := by
  cases l <;> fin_cases i <;> simp [successor,intermediateWidth]

theorem finalOrdinaryIndex_eq_steps (l : OddCharge.Label) (w e : ℕ) (i : Fin 4) :
    finalOrdinaryIndex l w e i =
      firstOrdinaryIndex (successor (l,(w:ℝ)) i).1 (intermediateWidth l w i) (firstOrdinaryIndex l w e) := by
  cases l <;> fin_cases i <;> rfl

private theorem raise_index_small (w e : ℕ) (h : e=1 ∨ e=2) :
    OddCharge.raiseIndex w e=1 ∨ OddCharge.raiseIndex w e=2 ∨ OddCharge.raiseIndex w e=4 := by
  rw [OddCharge.raiseIndex_mod]
  rcases (show w%4=0 ∨ w%4=1 ∨ w%4=2 ∨ w%4=3 from by
     have := Nat.mod_lt w (by decide : 0<4); omega) with A|A|A|A <;>
    rcases h with rfl|rfl <;> rw [A] <;> decide

/-- Both selected steps with the same small base e give a final index
in the three cases allowed by the exact ordinary charge. -/
theorem final_index_small (l : OddCharge.Label) (w e : ℕ) (i : Fin 4)
    (h : e=1 ∨ e=2) :
    finalOrdinaryIndex l w e i=1 ∨ finalOrdinaryIndex l w e i=2 ∨
      finalOrdinaryIndex l w e i=4 := by
  have E : e=1 ∨ e=2 ∨ e=4 := h.elim Or.inl (fun t => Or.inr (Or.inl t))
  cases l
  · exact E
  · exact raise_index_small w e h
  · fin_cases i
    · exact E
    · exact raise_index_small (2*w) e h
    · exact raise_index_small (1*w) e h
    · exact raise_index_small (1*w) e h
  · exact raise_index_small w e h


end
end StrongRudin.FixedPivot.OddHandoff

namespace StrongRudin.FixedPivot.OddLeafRamification
open Real StrongRudin.Archimedean OddHandoff OddHandoff.RealOrder NumberFieldWindow FontaineBridge SpectralPaper
open scoped NumberField IntermediateField
noncomputable section
variable {F : Type*} [Field F] [NumberField F]
local notation "p[" v "]" => NumberFieldWeights.p v
local instance leafPrime (v : V F) : Fact p[v].Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local instance leafPrimeNonunit (v : V F) : Fact (¬ IsUnit (p[v] : 𝓞_ℂ_[p[v]])) :=
  ⟨FontaineSource.cpInt_prime_nonunit p[v]⟩

/-- Finite intermediate field of the actual C_p, with its entire
normalized value group and positive tame absolute index. -/
structure IndexedField (v : V F) (e : ℕ) where
  E : IntermediateField ℚ_[p[v]] (CpAt v)
  finite : Module.Finite ℚ_[p[v]] E
  positive : 0<e
  tame : ¬p[v]∣e
  values : ∀ r : ℝ, (∃ z : CpAt v, z∈E ∧ z≠0 ∧ -log ‖z‖=r) ↔
    ∃ k : ℤ, r=(k:ℝ)/(e:ℝ)*log (p[v]:ℝ)

def rawRaisedIndex (e : ℕ) (k : ℤ) : ℕ := e*4/Nat.gcd 4 k.natAbs

/-- Exact single-step arithmetic remaining at the selected prime.
The field has to contain the input embedded field and the literal
selected fourth root. No two-step/payoff/phase-profile premise. -/
def FourthStepLaw (v : V F) : Prop :=
  ∀ (e : ℕ) (K : IndexedField v e) (z t : CpAt v),
    z∈K.E → z≠0 → t^4=z → ∀ k : ℤ,
    -log ‖z‖=(k:ℝ)/(e:ℝ)*log (p[v]:ℝ) →
      ∃ L : IndexedField v (rawRaisedIndex e k), K.E≤L.E ∧ t∈L.E

/-- Base-only arithmetic: the actual initial minor ratio lies in a
finite tame field, and for small r_p the actual base has e=r_p+1. -/
def BaseLaw {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} (D : Lifts F n x) (v : V F) : Prop :=
  ∀ u : PivotChoice, ∃ (e : ℕ) (K : IndexedField v e),
    ActualCompletion.inducingEmbedding v (projectiveRatio (initialPairAt D u)) ∈ K.E ∧
    (OddSum.pivotVP n p[v]≤1 → e=OddSum.pivotVP n p[v]+1)

/-- Data establishing where the indexed local field came from may be
tracked at every actual step. No such data are needed in the payoff
calculation, but they permit a restricted arithmetic law for global ratios. -/
def BaseLawWithProvenance {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (D : Lifts F n x) (v : V F) (P : ∀ (_z : F) e, IndexedField v e → Prop) : Prop :=
  ∀ u : PivotChoice, ∃ (e : ℕ) (K : IndexedField v e),
    ActualCompletion.inducingEmbedding v (projectiveRatio (initialPairAt D u)) ∈ K.E ∧
    (OddSum.pivotVP n p[v]≤1 → e=OddSum.pivotVP n p[v]+1) ∧
      P (projectiveRatio (initialPairAt D u)) e K

def FourthStepWithProvenance (v : V F) (P : ∀ (_z : F) e, IndexedField v e → Prop) : Prop :=
  ∀ (e : ℕ) (K : IndexedField v e) (z t : F), P z e K →
    ActualCompletion.inducingEmbedding v z∈K.E → z≠0 → t^4=z → ∀ k : ℤ,
    -log ‖ActualCompletion.inducingEmbedding v z‖=(k:ℝ)/(e:ℝ)*log (p[v]:ℝ) →
      ∃ L : IndexedField v (rawRaisedIndex e k),
        K.E≤L.E ∧ ActualCompletion.inducingEmbedding v t∈L.E ∧ P (phiRatio t) (rawRaisedIndex e k) L

private theorem image_in_phi {v : V F} (E : IntermediateField ℚ_[p[v]] (CpAt v)) {t : F}
    (h : ActualCompletion.inducingEmbedding v t∈E) :
    ActualCompletion.inducingEmbedding v (phiRatio t)∈E := by
  let g := ActualCompletion.inducingEmbedding v
  change g (2*(t^2+1)/(t+1)^2)∈E
  rw [map_div₀,map_mul,map_ofNat,map_add,map_pow,map_one,map_pow,map_add,map_one]
  have ht : g t∈E := h
  exact E.div_mem (E.mul_mem (E.natCast_mem 2) (E.add_mem (E.pow_mem ht (2:ℕ)) E.one_mem))
    (E.pow_mem (E.add_mem ht E.one_mem) (2:ℕ))

private theorem image_flagArgument_mem {v : V F} (E : IntermediateField ℚ_[p[v]] (CpAt v))
    {z : F×F} (h : ActualCompletion.inducingEmbedding v (projectiveRatio z)∈E)
    (l : OddCharge.Label) :
    ActualCompletion.inducingEmbedding v (flagArgument l z)∈E := by
  have hd : z.2/z.1=(projectiveRatio z)⁻¹ := by rw [projectiveRatio,inv_div]
  cases l
  · exact h
  · exact h
  · change ActualCompletion.inducingEmbedding v (1-projectiveRatio z)∈E
    rw [map_sub,map_one]
    exact E.sub_mem E.one_mem h
  · change ActualCompletion.inducingEmbedding v (z.2/z.1)∈E
    rw [hd,map_inv₀]
    exact E.inv_mem h

private theorem norm_nu (v : V F) (odd : (Q F).prime v≠2) {z : F} (nz : z≠0) :
    -log ‖ActualCompletion.inducingEmbedding v z‖ =
      ((Q F).oddRealOrder v odd).ν z*log (p[v]:ℝ) := by
  have E := (Q F).oddRealOrder_raw v odd z
  change (Q F).normalized v z = (-((Q F).oddRealOrder v odd).ν z)*log (p[v]:ℝ) at E
  rw [ActualCompletion.inducingEmbedding_normalized v nz,E,neg_mul,neg_neg]

private theorem single_index_eq (v : V F) (odd : (Q F).prime v≠2)
    {z : F×F} (ha : z.1≠0) (hb : z.2≠0) (hc : z.2-z.1≠0)
    {e : ℕ} (ep : 0<e) {k : ℤ} {l : OddCharge.Label} {w : ℕ}
    (profile : ((Q F).oddRealOrder v odd).labelDepth z=(l,(w:ℝ)))
    (val : -log ‖ActualCompletion.inducingEmbedding v (projectiveRatio z)‖ =
      (k:ℝ)/(e:ℝ)*log (p[v]:ℝ)) :
    rawRaisedIndex e k = firstOrdinaryIndex l w e := by
  let W := (Q F).oddRealOrder v odd
  have tag : W.localFlag z=l := congrArg Prod.fst profile
  have wid : W.localWidth z=(w:ℝ) := congrArg Prod.snd profile
  have nz : projectiveRatio z≠0 := div_ne_zero ha hb
  have le : log (p[v]:ℝ)≠0 := ((Q F).prime_log_pos v).ne'
  have ep' : 0<(e:ℝ) := by exact_mod_cast ep
  have eq := (norm_nu v odd nz).symm.trans val
  have er : (k:ℝ)=W.ν (projectiveRatio z)*(e:ℝ) :=
    (div_eq_iff ep'.ne').mp (mul_right_cancel₀ le eq.symm)
  have K : (k.natAbs:ℝ)= |W.ν (projectiveRatio z)| * (e:ℝ) := by
    have castAbs : (k.natAbs:ℝ)=|(k:ℝ)| := by
      calc
        (k.natAbs:ℝ) = ((k.natAbs:ℤ):ℝ) := (Int.cast_natCast _).symm
        _ = ((|k|:ℤ):ℝ) := congrArg (fun n : ℤ => (n:ℝ)) (Int.natCast_natAbs k)
        _ = _ := Int.cast_abs
    rw [castAbs,er,abs_mul,abs_of_pos ep']
  rw [W.abs_projectiveRatio_nu ha hb hc,tag,wid] at K
  unfold rawRaisedIndex firstOrdinaryIndex
  cases l
  · have A : k.natAbs=0 := by exact_mod_cast (by simpa using K : (k.natAbs:ℝ)=0)
    simp [A]
  · have A : k.natAbs=w*e := by exact_mod_cast (by simpa using K : (k.natAbs:ℝ)=(w:ℝ)*e)
    rw [A,OddCharge.raiseIndex]
  · have A : k.natAbs=0 := by exact_mod_cast (by simpa using K : (k.natAbs:ℝ)=0)
    simp [A]
  · have A : k.natAbs=w*e := by exact_mod_cast (by simpa using K : (k.natAbs:ℝ)=(w:ℝ)*e)
    rw [A,OddCharge.raiseIndex]

/-- All actual leaves produce the existing exact TameRatioWitness
from two genuine single-step extensions and the genuine base only. -/
theorem tameRatioWitness_with_provenance {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (D : Lifts F n x) (v : V F) (odd : (Q F).prime v≠2)
    (M : SignedMinorInput D ((Q F).oddRealOrder v odd) ((Q F).prime v))
    (start : ∀ u : PivotChoice, (initialPairAt D u).1≠0 ∧ (initialPairAt D u).2≠0 ∧
      (initialPairAt D u).1≠(initialPairAt D u).2)
    (P : ∀ (_z : F) e, IndexedField v e → Prop)
    (base : BaseLawWithProvenance D v P) (fourth : FourthStepWithProvenance v P) :
    TameRatioWitness (Q F) D v odd M ActualCompletion.TameInCp := by
  intro u k m i j
  let W := (Q F).oddRealOrder v odd
  let embed := ActualCompletion.inducingEmbedding v
  let z₀ := initialPairAt D u
  let z₁ := firstLeafPair D u k i
  let z₂ := leafPair D u k m i j
  let t₁ := firstLeafRatio D u k i
  let t₂ := lastLeafRatio D u k i (m i) j
  obtain ⟨_,_,H₁,P₁,H₂,P₂⟩ := selected_leaf_ratio_equations D u (start u) k m i j
  change t₁^4=projectiveRatio z₀ at H₁
  change projectiveRatio z₁=phiRatio t₁ at P₁
  change t₂^4=projectiveRatio z₁ at H₂
  change projectiveRatio z₂=phiRatio t₂ at P₂
  have nz₀ : projectiveRatio z₀≠0 := div_ne_zero (start u).1 (start u).2.1
  have NZ : (D.r (liftIndex u))^4≠(phaseFirst D u k i)^4 := by
    rw [D.r_pow,phaseFirst_pow]
    exact (start u).2.2
  have nzs₁ : z₁.1≠0 ∧ z₁.2≠0 ∧ z₁.2-z₁.1≠0 := stepNZ_of_ne_fourth NZ
  have nz₁ : projectiveRatio z₁≠0 := div_ne_zero nzs₁.1 nzs₁.2.1
  obtain ⟨e₀,K₀,mem₀,baseSmall,prov₀⟩ := base u
  obtain ⟨k₀,val₀⟩ := (K₀.values (-log ‖embed (projectiveRatio z₀)‖)).mp
    ⟨_,mem₀,(map_ne_zero embed).mpr nz₀,rfl⟩
  obtain ⟨K₁,_,r₁,prov₁⟩ := fourth e₀ K₀ (projectiveRatio z₀) t₁ prov₀ mem₀
    nz₀ H₁ k₀ val₀
  have mem₁ : embed (projectiveRatio z₁)∈K₁.E := by
    rw [P₁]
    exact image_in_phi K₁.E r₁
  obtain ⟨k₁,val₁⟩ := (K₁.values (-log ‖embed (projectiveRatio z₁)‖)).mp
    ⟨_,mem₁,(map_ne_zero embed).mpr nz₁,rfl⟩
  let e₁ := rawRaisedIndex e₀ k₀
  change IndexedField v e₁ at K₁
  have prov : P (projectiveRatio z₁) e₁ K₁ := P₁.symm ▸ prov₁
  obtain ⟨K₂,_,r₂,_⟩ := fourth e₁ K₁ (projectiveRatio z₁) t₂ prov mem₁
    nz₁ H₂ k₁ val₁
  have mem₂ : embed (projectiveRatio z₂)∈K₂.E := by
    rw [P₂]
    exact image_in_phi K₂.E r₂
  have final_mem : embed (oddChartArgument (Q F) v odd z₂)∈K₂.E :=
    image_flagArgument_mem K₂.E mem₂ (W.localFlag z₂)
  refine ⟨rawRaisedIndex e₁ k₁,K₂.positive,
    ⟨K₂.tame,K₂.E,K₂.finite,final_mem,K₂.values⟩,?_⟩
  intro profile small _
  have width : (M.integralWidth u:ℝ)=actualWidth D W u := M.integralWidth_eq u small
  have initial : W.labelDepth z₀=(actualTag D W u,(M.integralWidth u:ℝ)) :=
    Prod.ext rfl width.symm
  have mid := firstProfile_of_finalProfile D u W (start u) k m profile i
  change W.labelDepth z₁=successor (W.labelDepth z₀) i at mid
  rw [initial] at mid
  let l := actualTag D W u
  let w := M.integralWidth u
  let ℓ := (successor (l,(w:ℝ)) i).1
  have midNat : W.labelDepth z₁=(ℓ,(intermediateWidth l w i:ℝ)) := by
    rw [mid]
    exact Prod.ext rfl (successor_nat l w i)
  have hc₀ : z₀.2-z₀.1≠0 := sub_ne_zero.mpr (start u).2.2.symm
  have I₁ : e₁=firstOrdinaryIndex l w e₀ :=
    single_index_eq v odd (start u).1 (start u).2.1 hc₀ K₀.positive initial val₀
  have I₂ : rawRaisedIndex e₁ k₁=firstOrdinaryIndex ℓ (intermediateWidth l w i) e₁ :=
    single_index_eq v odd nzs₁.1 nzs₁.2.1 nzs₁.2.2 K₁.positive midNat val₁
  have He : e₀=OddSum.pivotVP n p[v]+1 := baseSmall small
  have S₀ : OddSum.pivotVP n p[v]≤1 := small
  have smallBase : OddSum.pivotVP n p[v]+1=1 ∨ OddSum.pivotVP n p[v]+1=2 := by omega
  change rawRaisedIndex e₁ k₁ =
      finalOrdinaryIndex l w (OddSum.pivotVP n p[v]+1) i ∧ _
  have out : rawRaisedIndex e₁ k₁=finalOrdinaryIndex l w (OddSum.pivotVP n p[v]+1) i := by
    rw [I₂,I₁,He,finalOrdinaryIndex_eq_steps]
  refine ⟨out,?_⟩
  rw [out]
  exact final_index_small l w _ i smallBase

theorem tameRatioWitness_of_base_and_fourth {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (D : Lifts F n x) (v : V F) (odd : (Q F).prime v≠2)
    (M : SignedMinorInput D ((Q F).oddRealOrder v odd) ((Q F).prime v))
    (start : ∀ u : PivotChoice, (initialPairAt D u).1≠0 ∧ (initialPairAt D u).2≠0 ∧
      (initialPairAt D u).1≠(initialPairAt D u).2)
    (base : BaseLaw D v) (fourth : FourthStepLaw v) :
    TameRatioWitness (Q F) D v odd M ActualCompletion.TameInCp := by
  apply tameRatioWitness_with_provenance D v odd M start (fun _ _ _ => True)
  · intro u
    obtain ⟨e,K,mem,small⟩ := base u
    exact ⟨e,K,mem,small,trivial⟩
  · intro e K z t _ mem nz pow k val
    let j := ActualCompletion.inducingEmbedding v
    obtain ⟨L,sub,root⟩ := fourth e K (j z) (j t) mem ((map_ne_zero j).mpr nz)
      ((map_pow j t 4).symm.trans (congrArg j pow)) k val
    exact ⟨L,sub,root,trivial⟩

#print axioms tameRatioWitness_with_provenance


set_option maxHeartbeats 650000 in
/-- Literal specialization combining the new branch coverage with
the previously checked canonical odd derivative/aggregate assembly. -/
theorem radical_odd_of_local_and_one_step
    {q a : ℤ} {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (hq : q≠0) (hn : StrictMono n) (hx : ∀ i, 0<x i) (hit : ∀ i, (x i)^2=a+q*n i)
    (cp : IsCoprime a q) (dv : 8 ∣ q)
    (B : FontaineSource.LocalTameDerivativeSource (CanonOddField n x))
    (base : let D := CanonicalRadicalField.lifts n x
      ∀ (v : WindowPlace D ↑(canonicalExtra D)),
        (Q (CanonOddField n x)).prime v.val ≠ 2 → BaseLaw D v.val)
    (step : let D := CanonicalRadicalField.lifts n x
      ∀ (v : WindowPlace D ↑(canonicalExtra D)),
        (Q (CanonOddField n x)).prime v.val ≠ 2 → FourthStepLaw v.val) :
    let D := CanonicalRadicalField.lifts n x
    letI := canonicalWindowFintype hn hx hit D
    let der := sharedDerivative (fun w => (FontaineSource.actualBaseSlot w).coeffChoices.placeJet)
    let Z := placeList D ↑(canonicalExtra D) der
    0.021*(progressionLogRoot q a (n 4)-pivotLog (fun i => (n i:ℝ))/2) -
      3*log (oddComplement (windowProductNat n):ℝ)/8 -
      pivotLog (fun i => (n i:ℝ))/8 ≤ finalPivotMean D Z.terms.Gfun := by
  let D := CanonicalRadicalField.lifts n x
  exact FontaineSource.radical_odd_of_local_source hq hn hx hit cp dv B
    (fun v odd => tameRatioWitness_of_base_and_fourth D v.val odd
      (FontaineSource.canonicalOddSignedTable hq hn hx hit cp v.val odd)
      (actualStart hn hx hit D) (base v odd) (step v odd))


end
end StrongRudin.FixedPivot.OddLeafRamification

#print axioms StrongRudin.FixedPivot.OddHandoff.selected_leaf_ratio_equations
#print axioms StrongRudin.FixedPivot.OddHandoff.firstProfile_of_finalProfile
#print axioms StrongRudin.FixedPivot.OddLeafRamification.tameRatioWitness_of_base_and_fourth
#print axioms StrongRudin.FixedPivot.OddLeafRamification.radical_odd_of_local_and_one_step

#print axioms StrongRudin.FixedPivot.OddHandoff.selected_leaf_is_finalMark
