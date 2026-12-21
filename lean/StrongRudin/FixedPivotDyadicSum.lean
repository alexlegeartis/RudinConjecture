import StrongRudin.FixedPivotNumberFieldHeight

namespace StrongRudin.FixedPivot
open Real Finset StrongRudin.Archimedean
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
variable {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

omit [NumberField F] in
private theorem integral_step_pair {r s : F} (hr : IsIntegral ℤ r) (hs : IsIntegral ℤ s) :
    IsIntegral ℤ (stepPair r s).1 ∧ IsIntegral ℤ (stepPair r s).2 :=
  ⟨(isIntegral_natCast (R := ℤ) (B := F) 2).mul ((hr.pow 2).add (hs.pow 2)),
   (hr.add hs).pow 2⟩

omit [NumberField F] in
private theorem integral_initial_pair (D : Lifts F n x) (u : InitialChoice) :
    IsIntegral ℤ (fieldPair x D.z u).1 ∧ IsIntegral ℤ (fieldPair x D.z u).2 := by
  have hz (σ : Label) (i : Fin 4) : IsIntegral ℤ (D.z σ i) := by
    apply IsIntegral.of_pow (n := 2) (by decide)
    rw [D.z_sq]
    exact (isIntegral_natCast _).sub (isIntegral_natCast _)
  let y (i : Fin 4) : F := if u.2 i then (x (u.1 (labelSlot i)):F) else -(x (u.1 (labelSlot i)):F)
  have hy (i : Fin 4) : IsIntegral ℤ (y i) := by
    unfold y
    split
    · exact isIntegral_intCast _
    · exact (isIntegral_intCast _).neg
  let m (i k : Fin 4) := y i*D.z u.1 k-y k*D.z u.1 i
  have hm (i k : Fin 4) : IsIntegral ℤ (m i k) :=
    ((hy i).mul (hz _ k)).sub ((hy k).mul (hz _ i))
  exact ⟨(hm 0 1).mul (hm 2 3), (hm 0 2).mul (hm 1 3)⟩

omit [NumberField F] in
/-- The actual homogeneous coordinates are integers at every finite place. -/
theorem finalMark_integral (D : Lifts F n x) (u : MarkIndex) :
    IsIntegral ℤ (finalMark D u).1 ∧ IsIntegral ℤ (finalMark D u).2 := by
  let i := liftIndex u.1
  let t := fourthChoice D.j (D.s i) u.2.1
  let v := fourthChoice D.j (D.s' i t) u.2.2
  have ht4 : t^4=(fieldPair x D.z i).2 :=
    (fourthChoice_pow D.j_sq (D.s i) u.2.1).trans (D.s_pow i)
  have hv4 : v^4=(stepPair (D.r i) t).2 :=
    (fourthChoice_pow D.j_sq (D.s' i t) u.2.2).trans (D.s'_pow i t ht4)
  have hr : IsIntegral ℤ (D.r i) := by
    apply IsIntegral.of_pow (n := 4) (by decide)
    rw [D.r_pow]
    exact (integral_initial_pair D i).1
  have ht : IsIntegral ℤ t := IsIntegral.of_pow (by decide) (ht4 ▸ (integral_initial_pair D i).2)
  have hs := integral_step_pair hr ht
  have hrr : IsIntegral ℤ (D.r' i t) := IsIntegral.of_pow (by decide) ((D.r'_pow i t ht4) ▸ hs.1)
  have hv : IsIntegral ℤ v := IsIntegral.of_pow (by decide) (hv4 ▸ hs.2)
  exact integral_step_pair hrr hv

theorem normalized_nonpos_of_integral (v : NumberField.FinitePlace F) {a : F}
    (ha : IsIntegral ℤ a) :
    (GlobalFinitePlaces.ofNumberField F).normalized v a ≤ 0 := by
  let P := GlobalFinitePlaces.ofNumberField F
  let z : NumberField.RingOfIntegers F := ⟨a,ha⟩
  have hz : a = algebraMap (NumberField.RingOfIntegers F) F z := rfl
  have h : v a ≤ 1 := by
    rw [hz, ← v.norm_embedding_eq]
    exact NumberField.FinitePlace.norm_le_one F v.maximalIdeal z
  have hv : 0 ≤ v a := by rw [← v.norm_embedding_eq]; exact norm_nonneg _
  unfold GlobalFinitePlaces.normalized
  exact mul_nonpos_of_nonneg_of_nonpos (P.logScale_pos v).le (log_nonpos hv h)

theorem dyadic_payoff_eq (c d : ℝ) : SpectralSlice.payoff 2 c d = min 0 d := by
  have he : SpectralSlice.ell ≠ 0 := by norm_num [SpectralSlice.ell]
  simp only [SpectralSlice.payoff,SpectralSlice.activeWeight,ne_eq,not_true_eq_false,false_and,
    ite_false,mul_zero,sub_zero,SpectralSlice.kernelArea,lt_self_iff_false]
  rw [mul_comm, mul_div_cancel_right₀ _ he]

namespace NumberFieldWindow

/-- A lower bound for each actual dyadic derivative gives the global B
bound on the shared place list, without a separate assumption on B. -/
theorem actual_dyadic_conjunct (D : Lifts F n x) (ex : Set ℕ)
    (der : F×F → NumberField.FinitePlace F → ℝ) [Fintype (WindowPlace D ex)]
    (localBound : ∀ (u : MarkIndex) (v : WindowPlace D ex),
      let Z := placeList D ex der
      let z := finalMark D u
      Z.p v = 2 → -(17/4)*log 2 + 2*max (Z.rawLog v z.1) (Z.rawLog v z.2) ≤ der z v.val) :
    let Z := placeList D ex der
    (-(17/4)*log 2 ≤ finalPivotMean D Z.terms.Bfun) := by
  let Z := placeList D ex der
  let K : ℝ := -(17/4)*log 2
  have m0 (v : WindowPlace D ex) : 0 ≤ Z.mass v :=
    ((GlobalFinitePlaces.ofNumberField F).mass_pos v.val).le
  have wt : (∑ v : WindowPlace D ex with Z.p v=2, Z.mass v) = 1 :=
    (GlobalFinitePlaces.ofNumberField F).retainedDyadic_weight (finalPlaceCoordinate D) ex
  have pointwise (u : MarkIndex) : K ≤ Z.terms.Bfun (finalMark D u) := by
    let z := finalMark D u
    let s (v : WindowPlace D ex) := max (Z.rawLog v z.1) (Z.rawLog v z.2)
    let P := GlobalFinitePlaces.ofNumberField F
    have loc (v : WindowPlace D ex) (hp : Z.p v=2) : K + 2*s v ≤ Z.payoff z v := by
      have s0 : s v ≤ 0 := max_le (normalized_nonpos_of_integral _ (finalMark_integral D u).1)
        (normalized_nonpos_of_integral _ (finalMark_integral D u).2)
      have K0 : K ≤ 0 := by unfold K; exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (log_nonneg (by norm_num))
      have h0 : K+2*s v ≤ 0 := by linarith only [K0,s0]
      have hd : K+2*s v ≤ Z.d z v := by
        change K+2*s v ≤ min (P.markDepth v.val z.1 z.2) (der z v.val)
        exact le_min (h0.trans (P.markDepth_nonneg _ _ _)) (localBound u v hp)
      unfold CommonPlaceList.payoff
      rw [hp,dyadic_payoff_eq]
      exact le_min h0 hd
    change K ≤ (∑ v : WindowPlace D ex with Z.p v=2, Z.mass v * Z.payoff z v) -
      2*(∑ v : WindowPlace D ex with Z.p v=2, Z.mass v * s v)
    calc
      K = (∑ v : WindowPlace D ex with Z.p v=2, Z.mass v) * K := by rw [wt,one_mul]
      _ = ∑ v : WindowPlace D ex with Z.p v=2, Z.mass v * K := sum_mul _ _ _
      _ ≤ ∑ v : WindowPlace D ex with Z.p v=2, Z.mass v * (Z.payoff z v-2*s v) := by
        apply sum_le_sum
        intro v hv
        apply mul_le_mul_of_nonneg_left _ (m0 v)
        have h := loc v (mem_filter.mp hv).2
        linarith only [h]
      _ = _ := by
        simp only [mul_sub,sum_sub_distrib]
        congr 1
        rw [mul_sum]
        apply sum_congr rfl
        intro _ _
        ring
  have hm := finalPivotMean_le D (fun _ => K) Z.terms.Bfun (by
    intro u t v ht hv
    obtain ⟨i,hi⟩ := finalMark_cover D u ht hv
    rw [← hi]
    exact pointwise i)
  simpa only [finalPivotMean_const,K] using hm

end NumberFieldWindow
end
end StrongRudin.FixedPivot
