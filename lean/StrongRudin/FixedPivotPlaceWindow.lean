import StrongRudin.FixedPivotSpectralPlaces
import StrongRudin.FiniteRadicalChoices
import StrongRudin.FixedPivotPlaceWeights

namespace StrongRudin.FixedPivot
open Real Finset StrongRudin.Archimedean
noncomputable section
variable {F V : Type*} [Field F] [CharZero F]
variable {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

abbrev MarkIndex := PivotChoice × Fin 4 × Fin 4

/-- All final marks, exact multiplicities included. -/
def finalMark (D : Lifts F n x) (u : MarkIndex) : F×F :=
  let t := fourthChoice D.j (D.s (liftIndex u.1)) u.2.1
  let v := fourthChoice D.j (D.s' (liftIndex u.1) t) u.2.2
  stepPair (D.r' (liftIndex u.1) t) v

omit [CharZero F] in
theorem finalMark_cover (D : Lifts F n x) (u : PivotChoice) {t v : F}
    (ht : t^4=(fieldPair x D.z (liftIndex u)).2)
    (hv : v^4=(stepPair (D.r (liftIndex u)) t).2) :
    ∃ p : MarkIndex, finalMark D p = stepPair (D.r' (liftIndex u) t) v := by
  obtain ⟨i,hi⟩ := fourthChoice_cover D.j_sq (ht.trans (D.s_pow (liftIndex u)).symm)
  obtain ⟨j,hj⟩ := fourthChoice_cover D.j_sq (hv.trans (D.s'_pow (liftIndex u) t ht).symm)
  exact ⟨(u,i,j),by rw [finalMark,hi,hj]⟩

private theorem step_mark_all_nonzero {r s : F} (h : r^4 ≠ s^4) :
    (stepPair r s).1 ≠ 0 ∧ (stepPair r s).2 ≠ 0 ∧
      (stepPair r s).2-(stepPair r s).1 ≠ 0 := by
  have h1 : r^2+s^2 ≠ 0 := by
    intro he
    have H : r^2 = -(s^2) := eq_neg_of_add_eq_zero_left he
    apply h
    rw [show (4:ℕ)=2*2 by decide,pow_mul r,pow_mul s,H]
    ring
  have h2 : r+s ≠ 0 := by
    intro he
    have H : r = -s := eq_neg_of_add_eq_zero_left he
    apply h
    rw [H]
    ring
  have h3 : r-s ≠ 0 := by
    intro he
    exact h (congrArg (·^4) (sub_eq_zero.mp he))
  refine ⟨mul_ne_zero (by norm_num) h1,pow_ne_zero _ h2,?_⟩
  rw [show (stepPair r s).2-(stepPair r s).1=-(r-s)^2 by unfold stepPair; ring]
  exact neg_ne_zero.mpr (pow_ne_zero _ h3)

/-- Exact three-coordinate list; excluding zero is necessary to use
the number-field finite-multiplicative-support theorem. -/
def finalPlaceCoordinate (D : Lifts F n x) (p : MarkIndex × Fin 3) : F :=
  let u := finalMark D p.1
  if p.2 = 0 then u.1 else if p.2 = 1 then u.2 else u.2-u.1

theorem finalPlaceCoordinate_ne_zero {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0 < x i) (hroot : ∀ i, (x i)^2=a+q*n i)
    (D : Lifts F n x) (p : MarkIndex × Fin 3) :
    finalPlaceCoordinate D p ≠ 0 := by
  let u := liftIndex p.1.1
  let t := fourthChoice D.j (D.s u) p.1.2.1
  let v := fourthChoice D.j (D.s' u t) p.1.2.2
  have ht : t^4=(fieldPair x D.z u).2 :=
    (fourthChoice_pow D.j_sq (D.s u) p.1.2.1).trans (D.s_pow u)
  have hv : v^4=(stepPair (D.r u) t).2 :=
    (fourthChoice_pow D.j_sq (D.s' u t) p.1.2.2).trans (D.s'_pow u t ht)
  have hfirst : (D.r u)^4 ≠ t^4 := by
    rw [D.r_pow u,ht]
    exact actual_pair_field_distinct hn hx hroot D u
  have hlast : (D.r' u t)^4 ≠ v^4 := by
    rw [D.r'_pow u t ht,hv]
    exact sub_ne_zero.mp (step_mark_all_nonzero hfirst).2.2 |>.symm
  have H := step_mark_all_nonzero hlast
  unfold finalPlaceCoordinate finalMark
  split_ifs
  · exact H.1
  · exact H.2.1
  · exact H.2.2

namespace GlobalFinitePlaces
variable (P : GlobalFinitePlaces F V)

def markFlag (v : V) (u : F×F) : Fin 3 :=
  if P.normalized v u.1 < P.normalized v u.2 then 0
  else if P.normalized v u.2 < P.normalized v u.1 then 2 else 1

/-- The single place-list object used by the analytic and averaging
estimates. The first-order local derivative in log units is the only
place-dependent value passed separately. -/
def actualPlaceList (D : Lifts F n x) (exceptional : Set ℕ)
    (deriv : F×F → V → ℝ) :
    CommonPlaceList F (P.retainedPlaces (finalPlaceCoordinate D) exceptional) where
  mass := fun v => P.mass v.val
  p := fun v => P.prime v.val
  c := fun u v => P.markDepth v.val u.1 u.2
  d := fun u v => min (P.markDepth v.val u.1 u.2) (deriv u v.val)
  flag := fun u v => P.markFlag v.val u
  rawLog := fun v z => P.normalized v.val z

theorem actualPlaceList_finite {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0 < x i) (hroot : ∀ i, (x i)^2=a+q*n i)
    (D : Lifts F n x) (exceptional : Set ℕ) (he : exceptional.Finite) :
    (P.retainedPlaces (finalPlaceCoordinate D) exceptional).Finite :=
  P.retainedPlaces_finite _ (finalPlaceCoordinate_ne_zero hn hx hroot D) _ he

def actualDyadicCoordinateLog (D : Lifts F n x) (exceptional : Set ℕ)
    (deriv : F×F → V → ℝ) [Fintype (P.retainedPlaces (finalPlaceCoordinate D) exceptional)] :
    DyadicCoordinateLog F := by
  refine CommonPlaceList.dyadicCoordinateLog (P.actualPlaceList D exceptional deriv) ?_ ?_ ?_ ?_
  · intro v _ a b ha hb
    exact P.normalized_mul v.val ha hb
  · intro v _ a _
    exact P.normalized_neg v.val a
  · intro v h k hk
    change P.prime v.val = 2 at h
    change P.normalized v.val (k:F) = _
    rw [P.normalized_nat v.val k hk,h]
    norm_num
  · exact P.retainedDyadic_weight _ _

omit [CharZero F] in
theorem actualPlace_off_support_zero (D : Lifts F n x) (exceptional : Set ℕ)
    {v : V} (hv : v ∉ P.retainedPlaces (finalPlaceCoordinate D) exceptional)
    (u : MarkIndex) {deriv : ℝ} (hd : 0 ≤ deriv) :
    P.markDepth v (finalMark D u).1 (finalMark D u).2 = 0 ∧
      min (P.markDepth v (finalMark D u).1 (finalMark D u).2) deriv = 0 := by
  have h := P.off_support_markDepth (finalPlaceCoordinate D) exceptional hv
    (u,0) (u,1) (u,2) (by simp [finalPlaceCoordinate]) deriv hd
  simpa [finalPlaceCoordinate] using h


omit [CharZero F] in
/-- In a discarded finite place the payoff is exactly zero once the
ordinary chart differential is integral. This is an equality, not a
decision to ignore all ordinary places. -/
theorem actualPlace_off_support_payoff_zero (D : Lifts F n x) (exceptional : Set ℕ)
    {v : V} (hv : v ∉ P.retainedPlaces (finalPlaceCoordinate D) exceptional)
    (u : MarkIndex) {deriv : ℝ} (hd : 0 ≤ deriv) :
    SpectralSlice.payoff (P.prime v) (P.markDepth v (finalMark D u).1 (finalMark D u).2)
      (min (P.markDepth v (finalMark D u).1 (finalMark D u).2) deriv) = 0 := by
  obtain ⟨h1,h2⟩ := P.actualPlace_off_support_zero D exceptional hv u hd
  rw [h2,h1]
  unfold SpectralSlice.payoff SpectralSlice.activeWeight
  split_ifs <;> simp [SpectralSlice.kernelArea]

end GlobalFinitePlaces
end
end StrongRudin.FixedPivot
#print axioms StrongRudin.FixedPivot.finalPlaceCoordinate_ne_zero
#print axioms StrongRudin.FixedPivot.GlobalFinitePlaces.actualPlaceList_finite
#print axioms StrongRudin.FixedPivot.GlobalFinitePlaces.actualDyadicCoordinateLog
#print axioms StrongRudin.FixedPivot.GlobalFinitePlaces.actualPlace_off_support_payoff_zero
