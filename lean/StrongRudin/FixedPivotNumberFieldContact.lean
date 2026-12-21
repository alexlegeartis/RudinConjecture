import StrongRudin.FixedPivotNumberFieldHeight
namespace StrongRudin.FixedPivot.NumberFieldWindow
open Real Finset StrongRudin.Archimedean
noncomputable section
variable {F : Type*} [Field F] [NumberField F]
variable {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
private def coordOfFlag (i : Fin 3) : Fin 3 :=
  if i=0 then 0 else if i=1 then 2 else 1
theorem chart_log_bound (A B C : ℝ) (ha : A ≤ max B C) (hb : B ≤ max A C)
    (hc : C ≤ max A B) (i : Fin 3) :
    (if i=0 then A else if i=1 then C else B) +
      (if (if A<B then (0:Fin 3) else if B<A then 2 else 1)=i
       then max A B-min (min A B) C else 0) ≤ max A B := by
  rcases lt_trichotomy A B with h|h|h
  · have e : C=B := le_antisymm (by simpa [max_eq_right h.le] using hc)
      ((le_max_iff.mp hb).resolve_left (not_le_of_gt h))
    fin_cases i <;> simp [h,e,max_eq_right h.le,min_eq_left h.le]
  · subst B
    have hc' : C≤A := by simpa using hc
    fin_cases i <;> simp [min_eq_right hc']
  · have e : C=A := le_antisymm (by simpa [max_eq_left h.le] using hc)
      ((le_max_iff.mp ha).resolve_left (not_le_of_gt h))
    fin_cases i <;> simp [h,not_lt_of_gt h,e,max_eq_left h.le,min_eq_right h.le,min_eq_left h.le]
private theorem finite_coord_contact (D : Lifts F n x) (ex : Set ℕ)
    (der : F×F → NumberField.FinitePlace F → ℝ) (u : MarkIndex)
    (h₀ : finalPlaceCoordinate D (u,0) ≠ 0) (h₁ : finalPlaceCoordinate D (u,1) ≠ 0)
    (h₂ : finalPlaceCoordinate D (u,2) ≠ 0) (v : WindowPlace D ex) (i : Fin 3) :
    let Z := placeList D ex der
    let p := finalMark D u
    Z.rawLog v (finalPlaceCoordinate D (u,coordOfFlag i)) +
      (if Z.flag p v=i then SpectralSlice.activeContact (Z.p v) (Z.c p v) else 0) ≤
      max (Z.rawLog v p.1) (Z.rawLog v p.2) := by
  let P := GlobalFinitePlaces.ofNumberField F
  let a := (finalMark D u).1
  let b := (finalMark D u).2
  let L := P.normalized v.val
  have A : a≠0 := by simpa [finalPlaceCoordinate,a] using h₀
  have B : b≠0 := by simpa [finalPlaceCoordinate,b] using h₁
  have C : b-a≠0 := by simpa [finalPlaceCoordinate,a,b] using h₂
  have ba : (b-a)+a ≠ 0 := by simpa using B
  have ab : b + -(b-a) ≠ 0 := by simpa [sub_eq_add_neg,add_comm] using A
  have sb : b + -a ≠ 0 := by simpa [sub_eq_add_neg] using C
  have la := P.normalized_triangle v.val ab
  have lb := P.normalized_triangle v.val ba
  have lc := P.normalized_triangle v.val sb
  rw [show b+-(b-a)=a by ring,P.normalized_neg] at la
  rw [sub_add_cancel,max_comm] at lb
  rw [← sub_eq_add_neg,P.normalized_neg,max_comm] at lc
  have h := chart_log_bound (L a) (L b) (L (b-a)) la lb lc i
  let Z := placeList D ex der
  let w := finalMark D u
  have Cpos : 0 ≤ Z.c w v := P.markDepth_nonneg v.val a b
  have alt : (if Z.flag w v=i then SpectralSlice.activeContact (Z.p v) (Z.c w v) else 0) ≤
      (if Z.flag w v=i then Z.c w v else 0) := by
    unfold SpectralSlice.activeContact
    split_ifs <;> linarith
  refine (add_le_add (le_refl _) alt).trans ?_
  fin_cases i <;>
    simpa [placeList,GlobalFinitePlaces.actualPlaceList,GlobalFinitePlaces.markDepth,
      GlobalFinitePlaces.markFlag,coordOfFlag,finalPlaceCoordinate,a,b,L,P,Z,w] using h
private def archMass (w : IP F) : ℝ := (w.mult:ℝ) / (Module.finrank ℚ F:ℝ)
private theorem archMass_avg (f : IP F → ℝ) :
    (∑ w, archMass w*f w) = normalizedEmbMean (fun w : IP F => w.mult) f := by
  unfold archMass normalizedEmbMean
  simp only [← Nat.cast_sum, NumberField.InfinitePlace.sum_mult_eq,div_eq_mul_inv]
  rw [sum_mul]
  exact sum_congr rfl (fun _ _ => by ring)
private theorem archMass_one : (∑ w : IP F, archMass w) = 1 := by
  unfold archMass
  simp only [div_eq_mul_inv,← sum_mul,← Nat.cast_sum,NumberField.InfinitePlace.sum_mult_eq]
  exact mul_inv_cancel₀ (by exact_mod_cast (Module.finrank_pos (R:=ℚ) (M:=F)).ne')
/-- Exact specialized product-formula contact budget for each of the
three projective targets, from the same actual branch representative,
field, finite place list, metric, and height used in the spectral bound. -/
theorem actual_contact (D : Lifts F n x) (ex : Set ℕ)
    (der : F×F → NumberField.FinitePlace F → ℝ) [Fintype (WindowPlace D ex)]
    (u : MarkIndex) (h₀ : finalPlaceCoordinate D (u,0) ≠ 0)
    (h₁ : finalPlaceCoordinate D (u,1) ≠ 0) (h₂ : finalPlaceCoordinate D (u,2) ≠ 0)
    (i : Fin 3) :
    let Z := placeList D ex der
    let p := finalMark D u
    SpectralSlice.groupedContact Z.mass Z.p (Z.c p) (Z.flag p) i ≤
      Z.terms.commonHeight (fun w : IP F => w.embedding) (fun w => w.mult)
        (windowMixedLog D ex der) p + SpectralSlice.S := by
  classical
  let Z := placeList D ex der
  let p := finalMark D u
  let z := finalPlaceCoordinate D (u,coordOfFlag i)
  let C (v : WindowPlace D ex) :=
    if Z.flag p v=i then SpectralSlice.activeContact (Z.p v) (Z.c p v) else 0
  let NF (v : WindowPlace D ex) := max (Z.rawLog v p.1) (Z.rawLog v p.2)
  let NA (w : IP F) := logNorm (w.embedding p.1) (w.embedding p.2)
  have nz : z≠0 := by
    fin_cases i
    · simpa [z,coordOfFlag] using h₀
    · simpa [z,coordOfFlag] using h₂
    · simpa [z,coordOfFlag] using h₁
  have hx : p.1≠0 := by simpa [p,finalPlaceCoordinate] using h₀
  have hy : p.2≠0 := by simpa [p,finalPlaceCoordinate] using h₁
  have hxy : p.2-p.1≠0 := by simpa [p,finalPlaceCoordinate] using h₂
  have Hprod := retained_product (finalPlaceCoordinate D) ex (u,coordOfFlag i) nz
  have HP : (∑ v : WindowPlace D ex,Z.mass v*Z.rawLog v z) +
      (∑ w : IP F,archMass w*log ‖w.embedding z‖) = 0 := by
    rw [archMass_avg]
    exact (add_comm _ _).trans Hprod
  have hf (v : WindowPlace D ex) : Z.rawLog v z + C v ≤ NF v :=
    finite_coord_contact D ex der u h₀ h₁ h₂ v i
  have ha (w : IP F) : log ‖w.embedding z‖ ≤ NA w + SpectralSlice.S := by
    have nzmap (r : F) (h : r ≠ 0) : w.embedding r ≠ 0 := by simpa using h
    have t := SpectralSlice.geometric_log_contacts (nzmap p.1 hx) (nzmap p.2 hy)
      (by simpa only [map_sub] using nzmap (p.2-p.1) hxy)
    fin_cases i
    · simpa [z,NA,logNorm,coordOfFlag,finalPlaceCoordinate,p] using t.1
    · simpa [z,NA,logNorm,coordOfFlag,finalPlaceCoordinate,p,map_sub] using t.2.2
    · simpa [z,NA,logNorm,coordOfFlag,finalPlaceCoordinate,p] using t.2.1
  have hh : Z.terms.commonHeight (fun w : IP F => w.embedding) (fun w => w.mult)
        (windowMixedLog D ex der) p =
      (∑ v : WindowPlace D ex,Z.mass v*NF v)+(∑ w : IP F,archMass w*NA w) := by
    rw [archMass_avg,add_comm]
    exact commonHeight_eq D ex der u h₀ h₁ h₂
  have bound := SpectralSlice.contact_from_product_formula Z.mass archMass
    (fun v => Z.rawLog v z) NF C (fun w => log ‖w.embedding z‖) NA
    (fun v => ((GlobalFinitePlaces.ofNumberField F).mass_pos v.val).le)
    (fun w => by unfold archMass; positivity) archMass_one hf ha HP hh
  have e : (∑ v : WindowPlace D ex,Z.mass v*C v) =
      SpectralSlice.groupedContact Z.mass Z.p (Z.c p) (Z.flag p) i := by
    unfold C SpectralSlice.groupedContact
    simp only [sum_filter,mul_ite,mul_zero]
  rw [e] at bound
  exact bound

theorem actual_contact_of_hits {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ k, 0 < x k) (hit : ∀ k, (x k)^2=a+q*n k)
    (D : Lifts F n x) (ex : Set ℕ)
    (der : F×F → NumberField.FinitePlace F → ℝ) [Fintype (WindowPlace D ex)]
    (u : MarkIndex) (i : Fin 3) :
    let Z := placeList D ex der
    let p := finalMark D u
    SpectralSlice.groupedContact Z.mass Z.p (Z.c p) (Z.flag p) i ≤
      Z.terms.commonHeight (fun w : IP F => w.embedding) (fun w => w.mult)
        (windowMixedLog D ex der) p + SpectralSlice.S :=
  actual_contact D ex der u (finalPlaceCoordinate_ne_zero hn hx hit D (u,0))
    (finalPlaceCoordinate_ne_zero hn hx hit D (u,1))
    (finalPlaceCoordinate_ne_zero hn hx hit D (u,2)) i

end
end StrongRudin.FixedPivot.NumberFieldWindow
#print axioms StrongRudin.FixedPivot.NumberFieldWindow.actual_contact_of_hits
