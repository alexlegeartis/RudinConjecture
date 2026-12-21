import StrongRudin.DyadicGlobalOrientedFirst
import StrongRudin.DyadicAllAffineDefects

namespace StrongRudin.Numeric.Concrete
open StrongRudin.Archimedean StrongRudin.FixedPivot
open FontaineSource FontaineBridge
open scoped NumberField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
local instance dyadicPointwisePrime (v : NumberField.FinitePlace F) :
    Fact (ActualCompletion.prime v).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local instance dyadicPointwiseNonunit (v : NumberField.FinitePlace F) :
    Fact (¬ IsUnit (ActualCompletion.prime v : 𝓞_ℂ_[ActualCompletion.prime v])) :=
  ⟨cpInt_prime_nonunit (ActualCompletion.prime v)⟩

/-- The actual second four-root pair is nonzero on both branches. -/
theorem actual_second_roots_nonzero
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0<x i) (hit : ∀ i, (x i)^2=a+q*n i)
    (D : Lifts F n x) (p : PivotChoice) (i k : Fin 4) :
    let u := liftIndex p
    let t := fourthChoice D.j (D.s u) i
    D.r' u t ≠ 0 ∧ fourthChoice D.j (D.s' u t) k ≠ 0 := by
  let u := liftIndex p
  let t := fourthChoice D.j (D.s u) i
  let r := D.r u
  have ht : t^4=(fieldPair x D.z u).2 :=
    (fourthChoice_pow D.j_sq (D.s u) i).trans (D.s_pow u)
  have neq : r^4≠t^4 := by
    rw [D.r_pow u,ht]
    exact actual_pair_field_distinct hn hx hit D u
  have nz₁ : (stepPair r t).1≠0 := by
    intro h
    have H : r^2+t^2=0 := (mul_eq_zero.mp h).resolve_left (by norm_num)
    apply neq
    have e : r^2=-(t^2) := eq_neg_of_add_eq_zero_left H
    calc
      r^4 = (r^2)^2 := by ring
      _ = t^4 := by rw [e]; ring
  have nz₂ : (stepPair r t).2≠0 := by
    intro h
    have H : r+t=0 := (pow_eq_zero_iff (by decide : (2:ℕ)≠0)).mp h
    apply neq
    rw [eq_neg_of_add_eq_zero_left H]
    ring
  constructor
  · intro hz
    change D.r' u t = 0 at hz
    exact nz₁ ((D.r'_pow u t ht).symm.trans (by simp [hz]))
  · intro hz
    change fourthChoice D.j (D.s' u t) k = 0 at hz
    exact nz₂ ((D.s'_pow u t ht).symm.trans
      ((fourthChoice_pow D.j_sq (D.s' u t) k).symm.trans (by simp [hz])))

/-- The exact D2 premise on every mark in any common number field
containing the dyadic base. It uses no external derivative theorem. -/
theorem actual_dyadic_D2
    (ζ α : F) (hζ : ζ^4 = -1) (hα : α^2-α-1=0)
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ i,0<x i) (hit : ∀ i, (x i)^2=a+q*n i)
    (D : Lifts F n x) (m : MarkIndex) (v : NumberField.FinitePlace F)
    (hp : ActualCompletion.prime v=2) :
    let J := fun (w : NumberField.FinitePlace F) => (actualBaseSlot w).coeffChoices.placeJet
    let z := finalMark D m;
    -(17/4:ℝ)*Real.log 2+2*max ((Q F).normalized v z.1) ((Q F).normalized v z.2) ≤
      sharedDerivative J z v := by
  rcases m with ⟨p,i,k⟩
  let u := liftIndex p
  let t := fourthChoice D.j (D.s u) i
  let r := D.r' u t
  let s := fourthChoice D.j (D.s' u t) k
  obtain ⟨hr,hs⟩ := actual_second_roots_nonzero hn hx hit D p i k
  obtain ⟨hri,hsi⟩ := actual_final_roots_integral D (p,i,k)
  have hz₁ : (stepPair r s).1≠0 := by
    simpa [finalPlaceCoordinate,finalMark,r,s,t,u] using
      finalPlaceCoordinate_ne_zero hn hx hit D ((p,i,k),0)
  have hz₂ : (stepPair r s).2≠0 := by
    simpa [finalPlaceCoordinate,finalMark,r,s,t,u] using
      finalPlaceCoordinate_ne_zero hn hx hit D ((p,i,k),1)
  have hz₃ : (stepPair r s).2-(stepPair r s).1≠0 := by
    simpa [finalPlaceCoordinate,finalMark,r,s,t,u] using
      finalPlaceCoordinate_ne_zero hn hx hit D ((p,i,k),2)
  exact pointwise_dyadic_from_ratio_bound v hp hr hs hri hsi hz₁ hz₂ hz₃
    (fun y sel hy δ hδ =>
      actual_global_oriented_ratio_first_bound ζ α hζ hα v hp hn hx hit D p i k y sel hy hδ)
    (canonicalDyadicAffineDefect_verified v hp)

end
end StrongRudin.Numeric.Concrete

#print axioms StrongRudin.Numeric.Concrete.actual_second_roots_nonzero
#print axioms StrongRudin.Numeric.Concrete.actual_dyadic_D2
