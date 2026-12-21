import StrongRudin.DyadicActualRatioTower
import StrongRudin.FixedPivotInducingEmbedding

namespace StrongRudin.FixedPivot
open StrongRudin.Archimedean IsDedekindDomain WithZero
open scoped NumberField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
variable {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

omit [NumberField F] in
private theorem dyadic_nat_int (m : ℕ) : IsIntegral ℤ (m:F) := by
  simpa only [map_natCast] using (isIntegral_algebraMap (R:=ℤ) (A:=F) (x:=(m:ℤ)))

omit [NumberField F] in
private theorem dyadic_int_int (m : ℤ) : IsIntegral ℤ (m:F) := by
  simpa only [eq_intCast] using (isIntegral_algebraMap (R:=ℤ) (A:=F) (x:=m))

omit [NumberField F] in
private theorem dyadic_fieldPair_integral (D : Lifts F n x) (p : InitialChoice) :
    IsIntegral ℤ (fieldPair x D.z p).1 ∧ IsIntegral ℤ (fieldPair x D.z p).2 := by
  have hz (i : Fin 4) : IsIntegral ℤ (D.z p.1 i) := by
    apply IsIntegral.of_pow (n:=2) (by decide)
    rw [D.z_sq]
    exact (dyadic_nat_int _).sub (dyadic_nat_int _)
  let y (i : Fin 4) : F := if p.2 i then (x (p.1 (labelSlot i)):F)
    else -(x (p.1 (labelSlot i)):F)
  have hy (i : Fin 4) : IsIntegral ℤ (y i) := by
    unfold y
    split
    · exact dyadic_int_int _
    · exact (dyadic_int_int _).neg
  have hm (i k : Fin 4) : IsIntegral ℤ (y i*D.z p.1 k-y k*D.z p.1 i) :=
    ((hy i).mul (hz k)).sub ((hy k).mul (hz i))
  exact ⟨(hm 0 1).mul (hm 2 3),(hm 0 2).mul (hm 1 3)⟩

omit [NumberField F] in
private theorem dyadic_stepPair_integral {r s : F}
    (hr : IsIntegral ℤ r) (hs : IsIntegral ℤ s) :
    IsIntegral ℤ (stepPair r s).1 ∧ IsIntegral ℤ (stepPair r s).2 :=
  ⟨(dyadic_nat_int 2).mul ((hr.pow 2).add (hs.pow 2)),(hr.add hs).pow 2⟩

omit [NumberField F] in
/-- The actual chosen final fourth roots are integers, so the larger
root used to normalize the projective dyadic chart has norm at most one. -/
theorem actual_final_roots_integral (D : Lifts F n x) (u : MarkIndex) :
    let p := liftIndex u.1
    let s := fourthChoice D.j (D.s p) u.2.1
    let R := D.r' p s
    let S := fourthChoice D.j (D.s' p s) u.2.2
    IsIntegral ℤ R ∧ IsIntegral ℤ S := by
  let p := liftIndex u.1
  let s := fourthChoice D.j (D.s p) u.2.1
  have hs4 : s^4 = (fieldPair x D.z p).2 :=
    (fourthChoice_pow D.j_sq (D.s p) u.2.1).trans (D.s_pow p)
  have hr : IsIntegral ℤ (D.r p) := by
    apply IsIntegral.of_pow (n:=4) (by decide)
    rw [D.r_pow]
    exact (dyadic_fieldPair_integral D p).1
  have hs : IsIntegral ℤ s := by
    apply IsIntegral.of_pow (n:=4) (by decide)
    rw [hs4]
    exact (dyadic_fieldPair_integral D p).2
  have H := dyadic_stepPair_integral hr hs
  refine ⟨?_,?_⟩
  · apply IsIntegral.of_pow (n:=4) (by decide)
    rw [D.r'_pow p s hs4]
    exact H.1
  · apply IsIntegral.of_pow (n:=4) (by decide)
    rw [fourthChoice_pow D.j_sq,D.s'_pow p s hs4]
    exact H.2

local instance rootNormPrime (v : NumberField.FinitePlace F) :
    Fact (ActualCompletion.prime v).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

theorem actual_norm_le_one_of_integral (v : NumberField.FinitePlace F) {y : F}
    (hy : IsIntegral ℤ y) : ‖ActualCompletion.inducingEmbedding v y‖ ≤ 1 := by
  have hv := v.maximalIdeal.valuation_le_one (K:=F) (⟨y,hy⟩ : 𝓞 F)
  rw [← ActualCompletion.completionToCp_algebraMap]
  apply (ActualCompletion.completionToCp_norm_le_one_iff v _).mpr
  have h := HeightOneSpectrum.adicCompletion.valued_coe F v.maximalIdeal y
  change (Valued.v : Valuation (ActualCompletion.localF v) ℤᵐ⁰)
    (algebraMap F (ActualCompletion.localF v) y) = v.maximalIdeal.valuation F y at h
  exact h.le.trans hv

end
end StrongRudin.FixedPivot

#print axioms StrongRudin.FixedPivot.actual_final_roots_integral
#print axioms StrongRudin.FixedPivot.actual_norm_le_one_of_integral
