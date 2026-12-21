import StrongRudin.FixedPivotRationalCoordinates

namespace StrongRudin.FixedPivot.NumberFieldWindow
open Real Finset StrongRudin.Archimedean
noncomputable section
variable {F : Type*} [Field F] [NumberField F]
variable {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

private theorem logNorm_scale {t a b : ℂ} (ht : t ≠ 0) (ha : a ≠ 0) :
    logNorm (t*a) (t*b)=log ‖t‖ + logNorm a b := by
  have et : normSquared (t*a) (t*b) = ‖t‖^2 * normSquared a b := by
    unfold normSquared
    rw [←mul_sub]
    simp only [Complex.normSq_mul,Complex.normSq_eq_norm_sq t]
    ring
  have pos : 0 < normSquared a b := normSquared_pos (Or.inl ha)
  have tpos := norm_pos_iff.mpr ht
  unfold logNorm tripNorm
  rw [et,log_sqrt (mul_nonneg (sq_nonneg _) pos.le), log_mul (pow_ne_zero _ tpos.ne') pos.ne',
    log_pow,log_sqrt pos.le]
  norm_num
  ring

omit [NumberField F] in
private theorem arch_rational_scale {I : Type*} [Fintype I] (φ : I → F →+* ℂ)
    (w : I → ℕ) (hw : 0 < ∑ i,w i) {a b : F} (C : RationalMarkCoords a b) :
    archTuple φ w (a,b) =
      archCoordinate φ w C.scale + logNorm (C.num:ℂ) (C.den:ℂ) := by
  have h_each (i : I) : logNorm (φ i a) (φ i b) =
      log ‖φ i C.scale‖ + logNorm (C.num:ℂ) (C.den:ℂ) := by
    have e₀ : φ i a = φ i C.scale*(C.num:ℂ) := by
      simpa only [map_mul,map_intCast] using congrArg (φ i) C.num_eq
    have e₁ : φ i b = φ i C.scale*(C.den:ℂ) := by
      simpa only [map_mul,map_intCast] using congrArg (φ i) C.den_eq
    rw [e₀,e₁]
    exact logNorm_scale (by simpa using C.scale_ne) (by exact_mod_cast C.num_ne)
  unfold archTuple archCoordinate normalizedEmbMean
  simp_rw [h_each,mul_add,sum_add_distrib,add_div]
  rw [←sum_mul]
  have H : (∑ i, (w i:ℝ)) ≠ 0 := by
    exact_mod_cast hw.ne'
  field_simp

private theorem int_sum_sq_least (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) (hc : b-a ≠ 0) :
    6 ≤ a^2+b^2+(b-a)^2 := by
  have ge1 (k : ℤ) (hk : k ≠ 0) : 1 ≤ k^2 := by
    have pos : 0 < k^2 := by positivity
    omega
  have A := ge1 a ha
  have B := ge1 b hb
  have C := ge1 (b-a) hc
  have big (k : ℤ) (hk : ¬(-1 ≤ k ∧ k ≤ 1)) : 4 ≤ k^2 := by
    have abs2 : (2:ℤ) ≤ |k| := by rw [←not_lt,abs_lt]; omega
    have hh := pow_le_pow_left₀ (by decide : (0:ℤ) ≤ 2) abs2 2
    rw [sq_abs] at hh
    norm_num at hh
    exact hh
  by_cases hsmall_a : -1≤a ∧ a≤1
  · by_cases hsmall_b : -1≤b ∧ b≤1
    · have H : a=1 ∨ a= -1 := by omega
      have J : b=1 ∨ b= -1 := by omega
      rcases H with rfl|rfl <;> rcases J with rfl|rfl
      · exact (hc (by norm_num)).elim
      · norm_num
      · norm_num
      · exact (hc (by norm_num)).elim
    · linarith only [A,big b hsmall_b,C]
  · linarith only [big a hsmall_a,B,C]

private theorem primitive_logNorm_lower (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : b-a ≠ 0) : log 12/2 ≤ 2*logNorm (a:ℂ) (b:ℂ) := by
  have h6 : 6/(sqrt (3:ℝ)) ≤ normSquared (a:ℂ) (b:ℂ) := by
    unfold normSquared
    rw [←Int.cast_sub,Complex.normSq_intCast,Complex.normSq_intCast,Complex.normSq_intCast]
    apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
    exact_mod_cast (show (6:ℤ)≤a*a+b*b+(b-a)*(b-a) by
      simpa only [pow_two] using int_sum_sq_least a b ha hb hc)
  have hp : 0 < 6/(sqrt (3:ℝ)) := by positivity
  have L := log_le_log hp h6
  have lg : log (6/sqrt (3:ℝ)) = log 12/2 := by
    rw [log_div (by norm_num) (by positivity),log_sqrt (by norm_num : (0:ℝ)≤3),
      show (6:ℝ)=2*3 by norm_num,log_mul (by norm_num) (by norm_num),
      show (12:ℝ)=2^2*3 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
    norm_num
    ring
  rw [lg] at L
  unfold logNorm tripNorm
  rw [log_sqrt (normSquared_pos (b:=(b:ℂ)) (Or.inl (by exact_mod_cast ha))).le]
  linarith only [L]

/-- The actual common height equals the archimedean norm of the primitive
integer pair. The retained list still contains the support of its common scalar. -/
theorem rational_commonHeight_eq (D : Lifts F n x) (ex : Set ℕ)
    (der : F×F → NumberField.FinitePlace F → ℝ) [Fintype (WindowPlace D ex)]
    (u : MarkIndex)
    (h₀ : finalPlaceCoordinate D (u,0) ≠ 0)
    (h₁ : finalPlaceCoordinate D (u,1) ≠ 0)
    (h₂ : finalPlaceCoordinate D (u,2) ≠ 0)
    (C : RationalMarkCoords (finalMark D u).1 (finalMark D u).2) :
    (placeList D ex der).terms.commonHeight (fun w : IP F => w.embedding) (fun w => w.mult)
        (windowMixedLog D ex der) (finalMark D u) = logNorm (C.num:ℂ) (C.den:ℂ) := by
  classical
  let P := GlobalFinitePlaces.ofNumberField F
  let Z := placeList D ex der
  let U := finalMark D u
  let s := (P.retainedPlaces (finalPlaceCoordinate D) ex).toFinset
  have supp : (fun v : NumberField.FinitePlace F => v C.scale).mulSupport ⊆ s := by
    intro v hv
    by_contra hs
    have hout : v ∉ P.retainedPlaces (finalPlaceCoordinate D) ex :=
      fun e => hs (Set.mem_toFinset.mpr e)
    have A : P.normalized v U.1 = 0 := by
      simpa [U,finalPlaceCoordinate] using P.off_support_log _ ex hout (u,0)
    have B : P.normalized v U.2 = 0 := by
      simpa [U,finalPlaceCoordinate] using P.off_support_log _ ex hout (u,1)
    have e := P.rational_mark_max_eq v C
    change max (P.normalized v U.1) (P.normalized v U.2) = P.normalized v C.scale at e
    rw [A,B,max_self] at e
    have pz := (mul_eq_zero.mp e.symm).resolve_left (P.logScale_pos v).ne'
    have pn : 0 < P.abv v C.scale := P.positive v C.scale_ne
    have one : P.abv v C.scale = 1 := by
      apply le_antisymm
      · exact (log_le_log_iff pn zero_lt_one).mp (by rw [pz,log_one])
      · exact (log_le_log_iff zero_lt_one pn).mp (by rw [pz,log_one])
    exact hv one
  have scaleFin :
      (∑ v : WindowPlace D ex, Z.mass v*P.normalized v.val C.scale) =
        ∑ v ∈ s, P.mass v*P.normalized v C.scale :=
    sum_set_coe (f:=fun v => P.mass v*P.normalized v C.scale) _
  have prod := GlobalFinitePlaces.product_formula_finite_window C.scale_ne s supp
  rw [←scaleFin] at prod
  have den :
      (∑ w : IP F, (w.mult:ℝ)) = (Module.finrank ℚ F:ℝ) := by
    rw [←Nat.cast_sum,NumberField.InfinitePlace.sum_mult_eq]
  have pprod : archCoordinate (fun w : IP F => w.embedding) (fun w => w.mult) C.scale +
      (∑ v : WindowPlace D ex, Z.mass v*P.normalized v.val C.scale) = 0 := by
    simpa only [archCoordinate,normalizedEmbMean,den] using prod
  rw [commonHeight_eq D ex der u h₀ h₁ h₂,arch_rational_scale _ _ archWeight_pos C]
  have he : (∑ v : WindowPlace D ex, Z.mass v*
      max (Z.rawLog v U.1) (Z.rawLog v U.2)) =
        (∑ v : WindowPlace D ex, Z.mass v*P.normalized v.val C.scale) := by
    apply sum_congr rfl
    intro v _
    exact congrArg (Z.mass v * ·) (P.rational_mark_max_eq v.val C)
  change _ + (∑ v : WindowPlace D ex, Z.mass v*
      max (Z.rawLog v U.1) (Z.rawLog v U.2)) = _
  rw [he]
  linarith only [pprod]

/-- The rational alternative of exactly CommonPlaceList.pointwise_spec
on the actual final pivot mark and complete place list. -/
theorem actual_rational_stop (D : Lifts F n x) (ex : Set ℕ)
    (der : F×F → NumberField.FinitePlace F → ℝ) [Fintype (WindowPlace D ex)]
    (u : MarkIndex)
    (h₀ : finalPlaceCoordinate D (u,0) ≠ 0)
    (h₁ : finalPlaceCoordinate D (u,1) ≠ 0)
    (h₂ : finalPlaceCoordinate D (u,2) ≠ 0) :
    let Z := placeList D ex der
    let U := finalMark D u
    (minpoly ℚ (U.1/U.2)).natDegree=1 →
      (∃ p₀ ≥ 3, (∑ v : WindowPlace D ex with Z.p v=p₀, Z.mass v)=1 ∧
        ∀ v, Z.p v=p₀ → 2*log (p₀:ℝ) ≤ Z.c U v) ∨
      ((log 12)/2 ≤ 2*Z.terms.commonHeight (fun w : IP F => w.embedding) (fun w => w.mult)
         (windowMixedLog D ex der) U ∧
       ∀ v, ¬ (Z.p v ≠ 2 ∧ log (Z.p v) < Z.c U v)) := by
  classical
  let Z := placeList D ex der
  let U := finalMark D u
  let P := GlobalFinitePlaces.ofNumberField F
  dsimp only
  have A : U.1 ≠ 0 := by simpa [U,finalPlaceCoordinate] using h₀
  have B : U.2 ≠ 0 := by simpa [U,finalPlaceCoordinate] using h₁
  have E : U.2-U.1 ≠ 0 := by simpa [U,finalPlaceCoordinate] using h₂
  intro hd
  obtain ⟨C⟩ := rational_coords_of_natDegree_one A B E hd
  by_cases active : ∃ v : WindowPlace D ex, Z.p v ≠ 2 ∧ log (Z.p v) < Z.c U v
  · obtain ⟨v,ne2,ac⟩ := active
    let p₀ := Z.p v
    have pri : p₀.Prime := P.isPrime v.val
    have h3 : 3≤p₀ := by
      have J := pri.two_le
      have he : p₀ ≠ 2 := ne2
      omega
    have keep : p₀ ∈ P.markedPrimes (finalPlaceCoordinate D) ex := v.property
    refine Or.inl ⟨p₀,h3,?_,?_⟩
    · exact P.retainedFiber_weight _ _ p₀ pri keep
    · have Lpos : 0 < log (p₀:ℝ) := P.prime_log_pos v.val
      let k := GlobalFinitePlaces.intDepthIndex C.num C.den p₀
      have eq : Z.c U v = (k:ℝ)*log (p₀:ℝ) := P.rational_mark_depth_eq v.val C
      change log (p₀:ℝ) < Z.c U v at ac
      rw [eq] at ac
      have J : (1:ℝ)<k := by
        by_contra! bad
        have he := mul_le_mul_of_nonneg_right bad Lpos.le
        linarith only [he,ac]
      have Jn : 1<k := by exact_mod_cast J
      intro w hw
      change 2*log (p₀:ℝ) ≤ P.markDepth w.val U.1 U.2
      change P.prime w.val=p₀ at hw
      rw [P.rational_mark_depth_eq w.val C,hw]
      change 2*log (p₀:ℝ) ≤ (k:ℝ)*log (p₀:ℝ)
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2≤k by omega)) Lpos.le
  · refine Or.inr ⟨?_,fun v h => active ⟨v,h⟩⟩
    rw [rational_commonHeight_eq D ex der u h₀ h₁ h₂ C]
    exact primitive_logNorm_lower C.num C.den C.num_ne C.den_ne C.diff_ne

/-- The rational branch with coordinate nonvanishing discharged from
the genuine square hits of the same fixed-pivot window. -/
theorem actual_rational_stop_of_hits {q a : ℤ} (hn : StrictMono n) (hx : ∀ k, 0 < x k)
    (hit : ∀ k, (x k)^2=a+q*n k)
    (D : Lifts F n x) (ex : Set ℕ)
    (der : F×F → NumberField.FinitePlace F → ℝ) [Fintype (WindowPlace D ex)]
    (u : MarkIndex) :
    let Z := placeList D ex der
    let U := finalMark D u
    (minpoly ℚ (U.1/U.2)).natDegree=1 →
      (∃ p₀ ≥ 3, (∑ v : WindowPlace D ex with Z.p v=p₀, Z.mass v)=1 ∧
        ∀ v, Z.p v=p₀ → 2*log (p₀:ℝ) ≤ Z.c U v) ∨
      ((log 12)/2 ≤ 2*Z.terms.commonHeight (fun w : IP F => w.embedding) (fun w => w.mult)
         (windowMixedLog D ex der) U ∧
       ∀ v, ¬ (Z.p v ≠ 2 ∧ log (Z.p v) < Z.c U v)) :=
  actual_rational_stop D ex der u (finalPlaceCoordinate_ne_zero hn hx hit D (u,0))
    (finalPlaceCoordinate_ne_zero hn hx hit D (u,1))
    (finalPlaceCoordinate_ne_zero hn hx hit D (u,2))

end
end StrongRudin.FixedPivot.NumberFieldWindow

#print axioms StrongRudin.FixedPivot.NumberFieldWindow.rational_commonHeight_eq
#print axioms StrongRudin.FixedPivot.NumberFieldWindow.actual_rational_stop
#print axioms StrongRudin.FixedPivot.NumberFieldWindow.actual_rational_stop_of_hits
