import StrongRudin.DyadicSelectedUniformizer

namespace StrongRudin.Numeric
open Polynomial WithZero StrongRudin.FixedPivot
open scoped IntermediateField
noncomputable section

/-- In the selected ratio field, the degree of the uniformizer polynomial
is at most the degree of the entire field. Its raw valuation exponent
is the base exponent divided by precisely that ramification degree. -/
theorem actualUniformizer_exponents
    {K T : Type*} [Field K] [Field T] [Algebra K T] [FiniteDimensional K T]
    (W : Valuation T ℤᵐ⁰) (b : W.valuationSubring) (r : ℕ)
    (degree : Module.finrank K T ≤ 16)
    (hW : ActualUniformizerSplice (K:=K) W b r) :
    let U := K⟮(b:T)⟯
    ∃ (VU : Valuation U ℤᵐ⁰) (π : T) (e : ℕ),
      0<e ∧ e≤16 ∧ (minpoly U π).natDegree=e ∧
      (W π).log * e = -(r:ℤ) ∧
      (∀ a : U, (W (algebraMap U T a)).log = (VU a).log*r) ∧
      VU ((minpoly U π).coeff 0) = exp (-1:ℤ) ∧
      ∀ i<e, VU ((minpoly U π).coeff i) < 1 := by
  let U := K⟮(b:T)⟯
  obtain ⟨VU,VT,π,w,d,e,H,hd,he,hr,hsU,hsT,hT,hU,hw,hπ,hres,hind,hspan,hfin,hmp,h0,hcoef⟩ := hW
  have h16 : e ≤ 16 := by
    have D := Module.finrank_dvd_finrank_left K U T
    rw [hfin] at D
    exact (Nat.le_of_dvd Module.finrank_pos D).trans degree
  have powLog {x : ℤᵐ⁰} (j : ℕ) : (x^j).log = x.log * j := by
    by_cases hx : x=0
    · subst x
      by_cases hj : j=0 <;> simp [hj]
    · rw [← exp_log hx,← exp_nsmul, log_exp,log_exp,Int.nsmul_eq_mul,mul_comm]
  refine ⟨VU,π,e,he,h16,hmp,?_,?_,h0,hcoef⟩
  · rw [hT,hπ,powLog,log_exp,neg_mul,one_mul,hr]
    push_cast
    ring
  · intro a
    rw [H,powLog]


theorem DyadicActualRatioTower.finiteDimensional
    {K E : Type*} [Field K] [Field E] [Algebra K E]
    {t₁ t₂ z₂ : E} (data : DyadicActualRatioTower (K:=K) t₁ t₂ z₂) :
    FiniteDimensional K K⟮t₁⟯⟮t₂⟯ := by
  have H₁ : IsIntegral K t₁ := by
    refine ⟨X^4 - C data.radicand₀, ⟨?_,?_⟩⟩
    · exact monic_X_pow_sub_C _ (by decide)
    · simp [data.first_pow]
  have H₂ : IsIntegral K⟮t₁⟯ t₂ := by
    refine ⟨X^4 - C data.radicand₁, ⟨?_,?_⟩⟩
    · exact monic_X_pow_sub_C _ (by decide)
    · simp [data.second_pow]
  let : FiniteDimensional K K⟮t₁⟯ := IntermediateField.adjoin.finiteDimensional H₁
  let : FiniteDimensional K⟮t₁⟯ K⟮t₁⟯⟮t₂⟯ := IntermediateField.adjoin.finiteDimensional H₂
  exact FiniteDimensional.trans K K⟮t₁⟯ _

/-- Convert the raw ambient scale to the dyadic order in units of the
order of 2. The exponent of a true uniformizer of the small field is
`1/(4e)`, independent of the ambient relative multiplier. -/
theorem dyadic_uniformizer_normalized_exponent {r e : ℕ} {k : ℤ}
    (hr : 0<r) (he : 0<e) (h : k*e = -(r:ℤ)) :
    -(k:ℝ)/(4*(r:ℝ)) = 1/(4*(e:ℝ)) := by
  have E : (k:ℝ)*(e:ℝ)=-(r:ℝ) := by exact_mod_cast h
  field_simp
  linarith only [E]


/-- The normalized order of the leading derivative term is at most
`v₂(e)+(e−1)/(4e) ≤ 271/64 < 17/4` for every actual branch degree. -/
theorem dyadic_leading_exponent_bound {e : ℕ} (e0 : 0<e) (e16 : e≤16) :
    (e.factorization 2:ℝ) + ((e:ℝ)-1)/(4*(e:ℝ)) ≤ 271/64 := by
  have p2 : Nat.Prime 2 := Nat.prime_two
  have D : 2^(e.factorization 2) ∣ e :=
    (p2.pow_dvd_iff_le_factorization e0.ne').2 le_rfl
  have BD := (Nat.le_of_dvd e0 D).trans e16
  have E : e.factorization 2≤4 := by
    by_contra! H
    have Z : 2^5 ≤ 2^(e.factorization 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have E' : (e.factorization 2:ℝ) ≤ 4 := by exact_mod_cast E
  have H0 : 0 < (e:ℝ) := by exact_mod_cast e0
  have H16 : (e:ℝ) ≤ 16 := by exact_mod_cast e16
  have T : ((e:ℝ)-1)/(4*(e:ℝ)) ≤ 15/64 := by
    apply (div_le_iff₀ (by positivity : 0 < 4*(e:ℝ))).2
    linarith only [H16]
  linarith only [E',T]

end
end StrongRudin.Numeric

#print axioms StrongRudin.Numeric.actualUniformizer_exponents

#print axioms StrongRudin.Numeric.DyadicActualRatioTower.finiteDimensional
#print axioms StrongRudin.Numeric.dyadic_uniformizer_normalized_exponent

#print axioms StrongRudin.Numeric.dyadic_leading_exponent_bound
