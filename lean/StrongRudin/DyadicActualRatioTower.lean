import StrongRudin.DyadicBaseCompletion
import StrongRudin.DyadicSelectedTower
import StrongRudin.FixedPivotPlaceWindow
import StrongRudin.FixedPivotActualCompletion

namespace StrongRudin.Numeric
open StrongRudin.Archimedean StrongRudin.FixedPivot IsDedekindDomain WithZero
open scoped IntermediateField NumberField
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The degree-two map in the two successive fourth-root steps, evaluated on the ratio
of the actual selected roots instead of adjoining both roots independently. -/
def dyadicRatioChart {R : Type*} [Field R] (t : R) : R :=
  2*(t^2+1)/(t+1)^2

private theorem map_dyadicRatioChart {K L : Type*} [Field K] [Field L]
    (j : K →+* L) (t : K) : j (dyadicRatioChart t) = dyadicRatioChart (j t) := by
  simp [dyadicRatioChart,map_ofNat]

private theorem chart_eq_step {R : Type*} [Field R] (r s : R)
    (hs : s ≠ 0) (hp : r+s ≠ 0) :
    dyadicRatioChart (r/s) = (stepPair r s).1/(stepPair r s).2 := by
  have h : r / s + 1 = (r+s)/s := by field_simp
  rw [dyadicRatioChart,h,stepPair]
  simp only [div_pow]
  field_simp

private theorem plus_ne_of_fourth_ne {R : Type*} [Field R] {r s : R} (h : r^4 ≠ s^4) :
    r+s ≠ 0 := by
  intro hn
  rw [eq_neg_of_add_eq_zero_left hn] at h
  exact h (by ring)

private theorem step_ne_of_fourth_ne {R : Type*} [Field R] {r s : R} (h : r^4 ≠ s^4) :
    (stepPair r s).1 ≠ (stepPair r s).2 := by
  intro he
  have hdiff : (r-s)^2=0 := by
    change 2*(r^2+s^2) = (r+s)^2 at he
    linear_combination he
  have heq : r-s=0 := by
    by_contra hz
    exact pow_ne_zero _ hz hdiff
  exact h (congrArg (· ^ 4) (sub_eq_zero.mp heq))

variable {F : Type*} [Field F] [CharZero F] {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

/-- The two ratios indexed by the very same phases used in `finalMark`. -/
def actualDyadicRatio₁ (D : Lifts F n x) (p : PivotChoice) (i : Fin 4) : F :=
  D.r (liftIndex p) / fourthChoice D.j (D.s (liftIndex p)) i

def actualDyadicRatio₂ (D : Lifts F n x) (p : PivotChoice) (i j : Fin 4) : F :=
  let s := fourthChoice D.j (D.s (liftIndex p)) i
  D.r' (liftIndex p) s / fourthChoice D.j (D.s' (liftIndex p) s) j

/-- The selected degree-small subfield, with witnesses for the actual branch rather
than for unrelated roots. The two field stages are definitional, not supplied as choices. -/
structure DyadicActualRatioTower {K E : Type*} [Field K] [Field E] [Algebra K E]
    (t₁ t₂ z₂ : E) where
  radicand₀ : K
  radicand₁ : K⟮t₁⟯
  first_pow : t₁^4 = algebraMap K E radicand₀
  second_pow : t₂^4 = algebraMap K⟮t₁⟯ E radicand₁
  second_chart_in_tower : K⟮t₁⟯⟮t₂⟯
  second_chart_eq : algebraMap K⟮t₁⟯⟮t₂⟯ E second_chart_in_tower = z₂
  degree_le : Module.finrank K K⟮t₁⟯⟮t₂⟯ ≤ 16

/-- Lift the *given* ambient root, not an arbitrary square-root sign. This is why the
four radicals of the actual minors can be brought into the selected base completion. -/
private theorem same_integer_difference_root
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    (lift : ∀ m n : ℕ, ∃ s : K, s^2 = (m:K)-(n:K))
    {t : E} {m n : ℕ} (h : t^2 = (m:E)-(n:E)) :
    ∃ s : K, algebraMap K E s = t := by
  obtain ⟨s,hs⟩ := lift m n
  have hh : (algebraMap K E s)^2 = t^2 := by
    rw [← map_pow,hs,map_sub,map_natCast,map_natCast,h]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with H|H
  · exact ⟨s,H⟩
  · exact ⟨-s,by rw [map_neg,H,neg_neg]⟩

private theorem fieldPair_commutes
    {K E : Type*} [Field K] [Field E]
    (j : K →+* E) (z : Label → Fin 4 → K) (u : InitialChoice) :
    (j (fieldPair x z u).1, j (fieldPair x z u).2) =
      fieldPair x (fun σ i => j (z σ i)) u := by
  classical
  simp only [fieldPair,map_mul,map_sub,apply_ite j,map_intCast,map_neg]

/-- The common field is only an ambient container. All existence and degree assertions
refer to the field generated over the supplied chosen dyadic base by two specified ratios. -/
theorem actualRatioTower_of_roots
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    (lift : ∀ m n : ℕ, ∃ s : K, s^2 = (m:K)-(n:K))
    (j : F →+* E) {q a : ℤ} (hn : StrictMono n) (hx : ∀ i, 0 < x i)
    (hroot : ∀ i, (x i)^2 = a+q*n i)
    (D : Lifts F n x) (p : PivotChoice) (i k : Fin 4) :
    Nonempty (DyadicActualRatioTower (K:=K) (j (actualDyadicRatio₁ D p i))
      (j (actualDyadicRatio₂ D p i k))
      (j ((finalMark D (p,i,k)).1 / (finalMark D (p,i,k)).2))) := by
  classical
  let u := liftIndex p
  let r := D.r u
  let s := fourthChoice D.j (D.s u) i
  let R := D.r' u s
  let S := fourthChoice D.j (D.s' u s) k
  let t₁ := j (r/s)
  let t₂ := j (R/S)
  let P₀ := fieldPair x D.z u
  have hs : s^4 = P₀.2 := (fourthChoice_pow D.j_sq _ _).trans (D.s_pow _)
  have hr : r^4 = P₀.1 := D.r_pow _
  have hRS : R^4 = (stepPair r s).1 ∧ S^4 = (stepPair r s).2 :=
    ⟨D.r'_pow u s hs,(fourthChoice_pow D.j_sq _ _).trans (D.s'_pow u s hs)⟩
  have hne : r^4 ≠ s^4 := hr.trans_ne (hs.trans_ne (actual_pair_field_distinct hn hx hroot D u).symm).symm
  have hne₂ : R^4 ≠ S^4 := by rw [hRS.1,hRS.2]; exact step_ne_of_fourth_ne hne
  have hass : P₀.2 ≠ 0 := by
    have hm₁ := (actual_minor_nonzero hn hx hroot u.1 (D.z u.1)
      (D.z_sq u.1) u.2 (i:=0) (j:=2) (by decide)).1
    have hm₂ := (actual_minor_nonzero hn hx hroot u.1 (D.z u.1)
      (D.z_sq u.1) u.2 (i:=1) (j:=3) (by decide)).1
    exact mul_ne_zero hm₁ hm₂
  have hs0 : s ≠ 0 := fun h => hass (hs.symm.trans (by simp [h]))
  have hS0 : S ≠ 0 := by
    intro h
    exact pow_ne_zero _ (plus_ne_of_fourth_ne hne) (hRS.2.symm.trans (by simp [h]))
  have hrad : ∀ (σ : Label) (v : Fin 4), ∃ b : K, algebraMap K E b = j (D.z σ v) := by
    intro σ v
    apply same_integer_difference_root lift
    rw [← map_pow,D.z_sq,map_sub,map_natCast,map_natCast]
  choose z hz using hrad
  let base := fieldPair x z u
  have hpair : (algebraMap K E base.1,algebraMap K E base.2) = (j P₀.1,j P₀.2) := by
    rw [fieldPair_commutes]
    simp_rw [hz]
    exact (fieldPair_commutes j D.z u).symm
  have h₀ : t₁^4 = algebraMap K E (base.1/base.2) := by
    dsimp [t₁]
    rw [← map_pow,div_pow,hr,hs,map_div₀,map_div₀]
    exact (congrArg (fun m : E × E => m.1/m.2) hpair).symm
  let b₁ : K⟮t₁⟯ := dyadicRatioChart (IntermediateField.AdjoinSimple.gen K t₁)
  have h₁ : t₂^4 = algebraMap K⟮t₁⟯ E b₁ := by
    change (j (R/S))^4 = K⟮t₁⟯.subtype b₁
    rw [← map_pow,div_pow,hRS.1,hRS.2,
      ← chart_eq_step r s hs0 (plus_ne_of_fourth_ne hne)]
    dsimp only [b₁]
    rw [map_dyadicRatioChart]
    exact (map_dyadicRatioChart K⟮t₁⟯.subtype
      (IntermediateField.AdjoinSimple.gen K t₁)).symm
  let chart : K⟮t₁⟯⟮t₂⟯ := dyadicRatioChart (IntermediateField.AdjoinSimple.gen K⟮t₁⟯ t₂)
  have hchart : algebraMap K⟮t₁⟯⟮t₂⟯ E chart =
      j ((finalMark D (p,i,k)).1 / (finalMark D (p,i,k)).2) := by
    change K⟮t₁⟯⟮t₂⟯.subtype chart =
      j ((stepPair R S).1 / (stepPair R S).2)
    dsimp only [chart]
    rw [← chart_eq_step R S hS0 (plus_ne_of_fourth_ne hne₂),map_dyadicRatioChart]
    exact map_dyadicRatioChart K⟮t₁⟯⟮t₂⟯.subtype
      (IntermediateField.AdjoinSimple.gen K⟮t₁⟯ t₂)
  exact ⟨⟨base.1/base.2,b₁,h₀,h₁,chart,hchart,two_selected_ratio_roots_degree h₀ h₁⟩⟩

/-- Actual chosen place theorem: the bottom field is the concrete dyadic completion
from `dyadicBase_completion_ready`; the same ambient place supplies all ratios/marks.
The relative degree bound is for the two-ratio field, not the common completion. -/
theorem actualRatioTower_at_chosen_place [NumberField F]
    (ζ α : F) (hζ : ζ^4 = -1) (hα : α^2-α-1=0)
    {q a : ℤ} (hn : StrictMono n) (hx : ∀ i, 0 < x i)
    (hroot : ∀ i, (x i)^2 = a+q*n i)
    (D : Lifts F n x) (p : PivotChoice) (i k : Fin 4) :
    let K := dyadicBaseField ζ α
    let _ := dyadicBase_numberField ζ α hζ hα
    ∀ (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver dyadicPrime]
      (w : HeightOneSpectrum (𝓞 F)) [w.asIdeal.LiesOver v.asIdeal],
      let L₀ := v.adicCompletion K
      let L := w.adicCompletion F
      let j := algebraMap F L
      let _ : Algebra L₀ L :=
        (ActualCompletion.completedMap (K:=K) (L:=F) v w).toAlgebra
      Nonempty (DyadicActualRatioTower (K:=L₀) (j (actualDyadicRatio₁ D p i))
        (j (actualDyadicRatio₂ D p i k))
        (j ((finalMark D (p,i,k)).1 / (finalMark D (p,i,k)).2))) := by
  intro K nf v hv w hw
  let : NumberField K := nf
  let := hv
  let := hw
  let L₀ := v.adicCompletion K
  let L := w.adicCompletion F
  let : Algebra L₀ L := (ActualCompletion.completedMap (K:=K) (L:=F) v w).toAlgebra
  have roots (m n : ℕ) : ∃ s : L₀, s^2 = (m:L₀)-(n:L₀) := by
    obtain ⟨s,hs⟩ := (dyadicBase_completion_ready ζ α hζ hα v).2.2
      ((m:ℚ_[2])-(n:ℚ_[2]))
    exact ⟨s,by simpa only [map_sub,map_natCast] using hs⟩
  exact actualRatioTower_of_roots roots (algebraMap F L) hn hx hroot D p i k

#print axioms StrongRudin.Numeric.actualRatioTower_of_roots
#print axioms StrongRudin.Numeric.actualRatioTower_at_chosen_place

end
end StrongRudin.Numeric
