import StrongRudin.FixedPivotPlaceWindow
import StrongRudin.FixedPivotNumberFieldPlaces

namespace StrongRudin.FixedPivot
open Real Finset StrongRudin.Archimedean
noncomputable section
variable {F : Type*} [Field F] [NumberField F]

namespace NumberFieldWindow

abbrev IP (F : Type*) [Field F] := NumberField.InfinitePlace F

theorem archWeight_pos : 0 < ∑ v : IP F, v.mult := by
  rw [NumberField.InfinitePlace.sum_mult_eq]
  exact Module.finrank_pos

private theorem sum_split {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (f : α → ℝ) :
    (∑ v : α with p v, f v)+(∑ v : α with ¬ p v, f v)=∑ v : α, f v :=
  sum_filter_add_sum_filter_not _ _ _

/-- Product formula on an actual retained list subtype. Nothing depends
on the differential or on how ordinary places are handled by the kernel. -/
theorem retained_product {ι : Type*} (coord : ι → F) (ex : Set ℕ)
    [Fintype ((GlobalFinitePlaces.ofNumberField F).retainedPlaces coord ex)]
    (k : ι) (hnz : coord k ≠ 0) :
    archCoordinate (fun w : IP F => w.embedding) (fun w => w.mult) (coord k) +
      (∑ v : (GlobalFinitePlaces.ofNumberField F).retainedPlaces coord ex,
        (GlobalFinitePlaces.ofNumberField F).mass v.val *
          (GlobalFinitePlaces.ofNumberField F).normalized v.val (coord k)) = 0 := by
  classical
  let P := GlobalFinitePlaces.ofNumberField F
  let S := P.retainedPlaces coord ex
  have supp : (fun v : NumberField.FinitePlace F => v (coord k)).mulSupport ⊆ S.toFinset := by
    intro v h
    have ht : v ∈ S := by
      by_contra nv
      exact h (P.off_support_unit coord ex nv k)
    exact Set.mem_toFinset.mpr ht
  have cast : (∑ v : S, P.mass v.val * P.normalized v.val (coord k)) =
      ∑ v ∈ S.toFinset, P.mass v * P.normalized v (coord k) :=
    sum_set_coe (f := fun v => P.mass v * P.normalized v (coord k)) S
  change archCoordinate _ _ (coord k) + (∑ v : S, P.mass v.val * P.normalized v.val (coord k)) = 0
  rw [cast]
  unfold archCoordinate normalizedEmbMean
  simp only [← Nat.cast_sum, NumberField.InfinitePlace.sum_mult_eq]
  exact GlobalFinitePlaces.product_formula_finite_window hnz S.toFinset supp

variable {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

abbrev WindowPlace (D : Lifts F n x) (ex : Set ℕ) :=
  (GlobalFinitePlaces.ofNumberField F).retainedPlaces (finalPlaceCoordinate D) ex

def placeList (D : Lifts F n x) (ex : Set ℕ)
    (der : F×F → NumberField.FinitePlace F → ℝ) :
    CommonPlaceList F (WindowPlace D ex) :=
  (GlobalFinitePlaces.ofNumberField F).actualPlaceList D ex der

def dyadicLog (D : Lifts F n x) (ex : Set ℕ) (der : F×F → NumberField.FinitePlace F → ℝ)
    [Fintype (WindowPlace D ex)] : DyadicCoordinateLog F :=
  (GlobalFinitePlaces.ofNumberField F).actualDyadicCoordinateLog D ex der

def windowMixedLog (D : Lifts F n x) (ex : Set ℕ) (der : F×F → NumberField.FinitePlace F → ℝ)
    [Fintype (WindowPlace D ex)] : MixedLog F :=
  mixedFromPlaces (fun w : IP F => w.embedding) (fun w => w.mult)
    archWeight_pos (dyadicLog D ex der)

/-- The mixed log in the proof is minus the log over exactly the odd
places of the finite list, because the other coordinates are units
outside that list. This uses the actual number-field product formula. -/
theorem mixed_coordinate_cancel (D : Lifts F n x) (ex : Set ℕ)
    (der : F×F → NumberField.FinitePlace F → ℝ) [Fintype (WindowPlace D ex)]
    (k : MarkIndex × Fin 3) (hnz : finalPlaceCoordinate D k ≠ 0) :
    (windowMixedLog D ex der).value (finalPlaceCoordinate D k) +
      (∑ v : WindowPlace D ex with (placeList D ex der).p v ≠ 2,
        (placeList D ex der).mass v * (placeList D ex der).rawLog v (finalPlaceCoordinate D k)) = 0 := by
  let Z := placeList D ex der
  let z := finalPlaceCoordinate D k
  have e := retained_product (finalPlaceCoordinate D) ex k hnz
  change archCoordinate (fun w : IP F => w.embedding) (fun w => w.mult) z +
    (∑ v : WindowPlace D ex, Z.mass v * Z.rawLog v z) = 0 at e
  have split := sum_split (fun v : WindowPlace D ex => Z.p v=2)
    (fun v => Z.mass v * Z.rawLog v z)
  rw [← split] at e
  change ((∑ v : WindowPlace D ex with Z.p v=2, Z.mass v * Z.rawLog v z) +
      archCoordinate (fun w : IP F => w.embedding) (fun w => w.mult) z) +
    (∑ v : WindowPlace D ex with Z.p v ≠ 2, Z.mass v * Z.rawLog v z) = 0
  linarith only [e]

/-- The common symmetric height in FixedPivot.Estimates is literally
the archimedean tuple height plus the normalized finite log sup-norm
over the exact same window places. There is no separate height input. -/
theorem commonHeight_eq (D : Lifts F n x) (ex : Set ℕ)
    (der : F×F → NumberField.FinitePlace F → ℝ) [Fintype (WindowPlace D ex)]
    (u : MarkIndex) (h₀ : finalPlaceCoordinate D (u,0) ≠ 0)
    (h₁ : finalPlaceCoordinate D (u,1) ≠ 0) (h₂ : finalPlaceCoordinate D (u,2) ≠ 0) :
    (placeList D ex der).terms.commonHeight (fun w : IP F => w.embedding) (fun w => w.mult)
        (windowMixedLog D ex der) (finalMark D u) =
      archTuple (fun w : IP F => w.embedding) (fun w => w.mult) (finalMark D u) +
        (∑ v : WindowPlace D ex, (placeList D ex der).mass v *
          max ((placeList D ex der).rawLog v (finalMark D u).1)
              ((placeList D ex der).rawLog v (finalMark D u).2)) := by
  let Z := placeList D ex der
  let j := windowMixedLog D ex der
  let a := (finalMark D u).1
  let b := (finalMark D u).2
  let o (y : F) := ∑ v : WindowPlace D ex with Z.p v ≠ 2, Z.mass v*Z.rawLog v y
  let fm (v : WindowPlace D ex) := Z.mass v * max (Z.rawLog v a) (Z.rawLog v b)
  have hc₀ : a ≠ 0 := by simpa [finalPlaceCoordinate,a] using h₀
  have hc₁ : b ≠ 0 := by simpa [finalPlaceCoordinate,b] using h₁
  have hc₂ : b-a ≠ 0 := by simpa [finalPlaceCoordinate,a,b] using h₂
  have p₀ : j.value a + o a = 0 := by
    simpa [finalPlaceCoordinate,Z,j,a,o] using mixed_coordinate_cancel D ex der (u,0) h₀
  have p₁ : j.value b + o b = 0 := by
    simpa [finalPlaceCoordinate,Z,j,b,o] using mixed_coordinate_cancel D ex der (u,1) h₁
  have p₂ : j.value (b-a) + o (b-a) = 0 := by
    simpa [finalPlaceCoordinate,Z,j,a,b,o] using mixed_coordinate_cancel D ex der (u,2) h₂
  have hodd : Z.terms.oddHeight (finalMark D u) =
      (∑ v : WindowPlace D ex with Z.p v ≠ 2, fm v) -
        (1/3)*(o a+o b+o (b-a)) := by
    have hloc v : Z.c (finalMark D u) v / 3 =
        max (Z.rawLog v a) (Z.rawLog v b) -
          (Z.rawLog v a + Z.rawLog v b + Z.rawLog v (b-a))/3 :=
      ((GlobalFinitePlaces.ofNumberField F).max_minus_mean_eq_markDepth v.val hc₀ hc₁ hc₂).symm
    change (∑ v : WindowPlace D ex with Z.p v ≠ 2, Z.mass v*(Z.c (finalMark D u) v/3)) = _
    simp only [hloc,mul_sub,div_eq_mul_inv,← mul_assoc,mul_add,sum_sub_distrib,sum_add_distrib,
      ← sum_mul]
    unfold fm o
    ring
  have split := sum_split (fun v : WindowPlace D ex => Z.p v=2) fm
  change Z.terms.oddHeight (finalMark D u)+
    (∑ v : WindowPlace D ex with Z.p v=2, fm v)+
    archTuple (fun w : IP F => w.embedding) (fun w => w.mult) (finalMark D u)-
    (1/3)*(j.value a+j.value b+j.value (b-a)) =
      archTuple (fun w : IP F => w.embedding) (fun w => w.mult) (finalMark D u) +
        ∑ v : WindowPlace D ex, fm v
  rw [hodd]
  linarith only [split,p₀,p₁,p₂]

end NumberFieldWindow
end
end StrongRudin.FixedPivot
#print axioms StrongRudin.FixedPivot.NumberFieldWindow.retained_product
#print axioms StrongRudin.FixedPivot.NumberFieldWindow.commonHeight_eq
