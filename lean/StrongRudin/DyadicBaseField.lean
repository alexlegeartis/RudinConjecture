import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.FieldTheory.AlgebraicClosure
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

open scoped NumberField
open Ideal IsDedekindDomain WithZero

namespace StrongRudin.Numeric
noncomputable section

abbrev dyadicPrime : Ideal ℤ := Ideal.span {(2 : ℤ)}

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private instance : dyadicPrime.IsMaximal :=
  ((Ideal.span_singleton_prime (show (2 : ℤ) ≠ 0 by decide)).mpr
    (Int.prime_iff_natAbs_prime.mpr Nat.prime_two)).isMaximal (by simp)

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
private theorem two_mem (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver dyadicPrime] :
    (2 : 𝓞 K) ∈ v.asIdeal := by
  have h : (2:ℤ) ∈ v.asIdeal.under ℤ := by
    rw [← v.asIdeal.over_def dyadicPrime]
    exact Ideal.subset_span (by simp)
  simpa only [Ideal.under, Ideal.mem_comap, map_ofNat] using h

/-- At a chosen dyadic place the cyclotomic generator forces a multiple of four in the
absolute ramification index. Here the index is of the place, not a global degree. -/
theorem four_dvd_dyadic_ramification
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver dyadicPrime]
    (z : 𝓞 K) (hz : z^4 = -1) :
    4 ∣ v.asIdeal.ramificationIdx ℤ := by
  let : v.asIdeal.IsPrime := v.isPrime
  let x := z - 1
  let u := 2*x^3 + 3*x^2 + 2*x + 1
  have hpol : x^4 = -(2*u) := by
    dsimp [x,u]
    linear_combination hz
  have ht := two_mem v
  have hx : x ∈ v.asIdeal := by
    apply v.isPrime.mem_of_pow_mem 4
    rw [hpol]
    exact v.asIdeal.neg_mem (v.asIdeal.mul_mem_right u ht)
  have hu : u ∉ v.asIdeal := by
    intro he
    have hq := Ideal.Quotient.eq_zero_iff_mem.mpr hx
    have hq' := Ideal.Quotient.eq_zero_iff_mem.mpr he
    change Ideal.Quotient.mk v.asIdeal (2*x^3 + 3*x^2 + 2*x + 1) = 0 at hq'
    simp [hq, show (3:ℕ) ≠ 0 by decide, show (2:ℕ) ≠ 0 by decide] at hq'
  have hwu := v.intValuation_eq_one_iff.mpr hu
  have hxx : x ≠ 0 := by
    intro h
    rw [h] at hpol
    simp only [zero_pow (show (4:ℕ) ≠ 0 by decide), zero_eq_neg] at hpol
    exact (mul_ne_zero (by norm_num) (fun e => hu (by rw [e]; exact v.asIdeal.zero_mem))) hpol
  have hv := congrArg v.intValuation hpol
  rw [map_pow, v.intValuation.map_neg, map_mul, hwu, mul_one] at hv
  rw [v.intValuation_eq_exp_neg_multiplicity hxx,
    v.intValuation_eq_exp_neg_multiplicity (show (2 : 𝓞 K) ≠ 0 by norm_num),
    ← exp_nsmul, Int.nsmul_eq_mul, exp_inj] at hv
  have hp : Ideal.map (algebraMap ℤ (𝓞 K)) dyadicPrime ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot (by simp)
  have hm := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity dyadicPrime v.asIdeal hp
  rw [Ideal.map_span, Set.image_singleton, map_ofNat] at hm
  rw [hm]
  refine ⟨multiplicity v.asIdeal (Ideal.span {x}), ?_⟩
  push_cast at hv
  exact_mod_cast (by omega :
    (multiplicity v.asIdeal (Ideal.span {(2:𝓞 K)}):ℤ) =
      (4:ℤ) * (multiplicity v.asIdeal (Ideal.span {x}):ℤ))

/-- The genuine quadratic generator is integral at 2, whereas its unit-radical
presentation by `sqrt 5` cannot justify unramifiedness at exponent 2. -/
theorem dyadic_f_at_least_two
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver dyadicPrime]
    (a : 𝓞 K) (ha : a^2 - a - 1 = 0) :
    2 ≤ v.asIdeal.inertiaDeg ℤ := by
  let : v.asIdeal.IsPrime := v.isPrime
  let : v.asIdeal.IsMaximal := v.isPrime.isMaximal v.ne_bot
  let q := Ideal.Quotient.mk v.asIdeal
  have hq := congrArg q ha
  simp only [map_sub, map_pow, map_one, map_zero] at hq
  have h0 : q a ≠ 0 := by
    intro h
    rw [h] at hq
    norm_num at hq
  have h1 : q a ≠ 1 := by
    intro h
    rw [h] at hq
    norm_num at hq
  have hcard : Nat.card ((𝓞 K) ⧸ v.asIdeal) = 2^(v.asIdeal.inertiaDeg ℤ) := by
    exact (Ideal.pow_inertiaDeg 2 v.asIdeal).symm
  let : Finite ((𝓞 K) ⧸ v.asIdeal) := by
    apply Nat.finite_of_card_ne_zero
    rw [hcard]
    positivity
  let f : Fin 3 → (𝓞 K) ⧸ v.asIdeal := ![0,1,q a]
  have hinj : Function.Injective f := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [f]
  have hle := Nat.card_le_card_of_injective f hinj
  simp only [Nat.card_fin, hcard] at hle
  by_contra! h
  interval_cases (v.asIdeal.inertiaDeg ℤ) <;> norm_num at hle

/-- In a generated field of degree at most eight, the two explicit generators force
absolute dyadic ramification four and residue degree two, at any chosen place. -/
theorem dyadic_ef_eq
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver dyadicPrime]
    (z a : 𝓞 K) (hz : z^4 = -1) (ha : a^2 - a - 1 = 0)
    (hdegree : Module.finrank ℚ K ≤ 8) :
    v.asIdeal.ramificationIdx ℤ = 4 ∧ v.asIdeal.inertiaDeg ℤ = 2 := by
  classical
  let : v.asIdeal.IsPrime := v.isPrime
  let : Module.Flat ℤ (𝓞 K) := inferInstance
  let : Fintype (dyadicPrime.primesOver (𝓞 K)) := Fintype.ofFinite _
  have hs := Ideal.sum_ramification_inertia_eq_finrank dyadicPrime (𝓞 K)
  rw [NumberField.RingOfIntegers.rank] at hs
  let p : dyadicPrime.primesOver (𝓞 K) := ⟨v.asIdeal, v.isPrime, inferInstance⟩
  have hle := Finset.single_le_sum
    (f := fun I : dyadicPrime.primesOver (𝓞 K) => I.1.ramificationIdx ℤ * I.1.inertiaDeg ℤ)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ p)
  rw [hs] at hle
  have hepos : 0 < v.asIdeal.ramificationIdx ℤ := Ideal.ramificationIdx_pos v.asIdeal ℤ
  have hf := dyadic_f_at_least_two v a ha
  obtain ⟨k,hk⟩ := four_dvd_dyadic_ramification v z hz
  change v.asIdeal.ramificationIdx ℤ * v.asIdeal.inertiaDeg ℤ ≤ Module.finrank ℚ K at hle
  have he : 4 ≤ v.asIdeal.ramificationIdx ℤ := by omega
  have he₄ : v.asIdeal.ramificationIdx ℤ = 4 := by
    nlinarith only [he,hf,hle,hdegree,
      Nat.mul_le_mul_left (v.asIdeal.ramificationIdx ℤ) hf]
  rw [he₄] at hle
  constructor
  · exact he₄
  · omega

#print axioms StrongRudin.Numeric.dyadic_ef_eq

end
end StrongRudin.Numeric

namespace StrongRudin.Numeric
open scoped IntermediateField
open Polynomial
noncomputable section

private def alphaPoly (R : Type*) [Ring R] : R[X] := X^2 - X - 1

private theorem alphaMonic (R : Type*) [Ring R] [Nontrivial R] :
    (alphaPoly R).Monic := by
  have h : (X:R[X]).degree < (X^2:R[X]).degree := by
    rw [degree_X,degree_X_pow]
    decide
  unfold alphaPoly
  apply ((monic_X_pow 2).sub_of_left h).sub_of_left
  rw [degree_sub_eq_left_of_degree_lt h, degree_one, degree_X_pow]
  decide

private theorem alphaNatDegree (R : Type*) [Ring R] [Nontrivial R] :
    (alphaPoly R).natDegree = 2 := by
  have h : (X:R[X]).natDegree < (X^2:R[X]).natDegree := by simp
  unfold alphaPoly
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_sub_eq_left_of_natDegree_lt h, natDegree_X_pow]
  rw [natDegree_sub_eq_left_of_natDegree_lt h,natDegree_X_pow,natDegree_one]
  decide

private theorem integralZeta {R F : Type*} [CommRing R] [Ring F] [Algebra R F] (x : F)
    (hx : x^4 = -1) : IsIntegral R x := by
  refine ⟨X^4 - C (-1:R),monic_X_pow_sub_C _ (by decide),?_⟩
  simp [hx]

private theorem integralAlpha {R F : Type*} [CommRing R] [Nontrivial R]
    [Ring F] [Algebra R F] (x : F)
    (hx : x^2 - x - 1 = 0) : IsIntegral R x := by
  refine ⟨alphaPoly R, alphaMonic R, ?_⟩
  simpa [alphaPoly] using hx

variable {E : Type*} [Field E] [CharZero E]

/-- Explicit degree-eight candidate, adjoining the integral golden-ratio generator, not
taking its square-root presentation to be an unramified unit radical at 2. -/
abbrev dyadicBaseField (z a : E) := ℚ⟮z⟯⟮a⟯

theorem dyadicBase_degree_le (z a : E) (hz : z^4 = -1) (ha : a^2 - a - 1 = 0) :
    Module.finrank ℚ (dyadicBaseField z a) ≤ 8 := by
  have hzint := integralZeta (R:=ℚ) z hz
  have haint := integralAlpha (R:=ℚ⟮z⟯) a ha
  have hzdeg : Module.finrank ℚ ℚ⟮z⟯ ≤ 4 := by
    rw [IntermediateField.adjoin.finrank hzint]
    have h : aeval z (X^4-C (-1:ℚ)) = 0 := by simp [hz]
    have hd := natDegree_le_of_dvd (minpoly.dvd ℚ z h)
      (monic_X_pow_sub_C (-1:ℚ) (show (4:ℕ) ≠ 0 by decide)).ne_zero
    simpa only [natDegree_X_pow_sub_C] using hd
  have hadeg : Module.finrank ℚ⟮z⟯ (dyadicBaseField z a) ≤ 2 := by
    rw [IntermediateField.adjoin.finrank haint]
    have h : aeval a (alphaPoly ℚ⟮z⟯) = 0 := by simpa [alphaPoly] using ha
    have hd := natDegree_le_of_dvd (minpoly.dvd ℚ⟮z⟯ a h)
      (alphaMonic ℚ⟮z⟯).ne_zero
    simpa only [alphaNatDegree] using hd
  rw [← Module.finrank_mul_finrank ℚ ℚ⟮z⟯ (dyadicBaseField z a)]
  exact Nat.mul_le_mul hzdeg hadeg

theorem dyadicBase_numberField (z a : E) (hz : z^4 = -1) (ha : a^2 - a - 1 = 0) :
    NumberField (dyadicBaseField z a) := by
  let : FiniteDimensional ℚ ℚ⟮z⟯ :=
    IntermediateField.adjoin.finiteDimensional (integralZeta (R:=ℚ) z hz)
  let : FiniteDimensional ℚ⟮z⟯ (dyadicBaseField z a) :=
    IntermediateField.adjoin.finiteDimensional (integralAlpha (R:=ℚ⟮z⟯) a ha)
  exact { to_charZero := inferInstance
          to_finiteDimensional := FiniteDimensional.trans ℚ ℚ⟮z⟯ (dyadicBaseField z a) }

private theorem dyadicBase_integral_generators (z a : E) (hz : z^4 = -1)
    (ha : a^2 - a - 1 = 0) :
    let _ := dyadicBase_numberField z a hz ha
    ∃ Z A : 𝓞 (dyadicBaseField z a), Z^4 = -1 ∧ A^2-A-1 = 0 := by
  let _ := dyadicBase_numberField z a hz ha
  let Z := algebraMap ℚ⟮z⟯ (dyadicBaseField z a) (IntermediateField.AdjoinSimple.gen ℚ z)
  let A := IntermediateField.AdjoinSimple.gen ℚ⟮z⟯ a
  have hZ : Z^4 = -1 := by
    apply (dyadicBaseField z a).subtype.injective
    simpa [Z] using hz
  have hA : A^2-A-1 = 0 := by
    apply (dyadicBaseField z a).subtype.injective
    change a^2-a-1=0
    exact ha
  refine ⟨⟨Z,integralZeta (R:=ℤ) Z hZ⟩,⟨A,integralAlpha (R:=ℤ) A hA⟩,?_,?_⟩
  · apply NumberField.RingOfIntegers.coe_injective
    change Z^4 = -1
    exact hZ
  · apply NumberField.RingOfIntegers.coe_injective
    change A^2-A-1=0
    exact hA

theorem dyadicBase_ef (z a : E) (hz : z^4 = -1) (ha : a^2-a-1 = 0) :
    let _ := dyadicBase_numberField z a hz ha
    ∀ (v : HeightOneSpectrum (𝓞 (dyadicBaseField z a))), v.asIdeal.LiesOver dyadicPrime →
      v.asIdeal.ramificationIdx ℤ = 4 ∧ v.asIdeal.inertiaDeg ℤ = 2 := by
  intro nf v hv
  let : NumberField (dyadicBaseField z a) := nf
  let := hv
  obtain ⟨Z,A,hZ,hA⟩ := dyadicBase_integral_generators z a hz ha
  exact dyadic_ef_eq v Z A hZ hA (dyadicBase_degree_le z a hz ha)

/-- The completion at the selected prime has normalized unit (1/4):
its integer-valued discrete valuation is onto and takes `2` to exponent `-4`. -/
theorem dyadic_completion_scale
    {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver dyadicPrime]
    (he : v.asIdeal.ramificationIdx ℤ = 4) :
    (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) 2 = exp (-4:ℤ) ∧
      Function.Surjective (Valued.v : v.adicCompletion K → ℤᵐ⁰) := by
  let := v.isPrime
  have hp : Ideal.map (algebraMap ℤ (𝓞 K)) dyadicPrime ≠ ⊥ :=
    Ideal.map_ne_bot_of_ne_bot (by simp)
  have hm := Ideal.IsDedekindDomain.ramificationIdx_eq_multiplicity dyadicPrime v.asIdeal hp
  rw [Ideal.map_span, Set.image_singleton, map_ofNat, he] at hm
  refine ⟨?_,v.valuedAdicCompletion_surjective K⟩
  have h := v.valuedAdicCompletion_eq_valuation (K:=K) (2 : 𝓞 K)
  simp only [map_ofNat] at h
  exact h.trans (by
    rw [show (2:K) = algebraMap (𝓞 K) K 2 by rfl, v.valuation_of_algebraMap,
      v.intValuation_eq_exp_neg_multiplicity (show (2:𝓞 K) ≠ 0 by norm_num),← hm]
    norm_num)

/-- Concrete number-field witnesses are available nonconditionally in the algebraic
closure, with the actual dyadic place supplied by lying over. -/
theorem exists_dyadic_base_completion :
    ∃ (z a : AlgebraicClosure ℚ) (hz : z^4 = -1) (ha : a^2-a-1=0),
      let _ := dyadicBase_numberField z a hz ha
      ∃ (v : HeightOneSpectrum (𝓞 (dyadicBaseField z a))),
        v.asIdeal.LiesOver dyadicPrime ∧
        v.asIdeal.ramificationIdx ℤ = 4 ∧ v.asIdeal.inertiaDeg ℤ = 2 ∧
        (Valued.v : Valuation (v.adicCompletion (dyadicBaseField z a)) ℤᵐ⁰) 2 =
          exp (-4:ℤ) ∧
        Function.Surjective (Valued.v : v.adicCompletion (dyadicBaseField z a) → ℤᵐ⁰) := by
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (-1:AlgebraicClosure ℚ) (show 0<4 by decide)
  obtain ⟨s,hs⟩ := IsAlgClosed.exists_pow_nat_eq (5:AlgebraicClosure ℚ) (show 0<2 by decide)
  let a := (1+s)/2
  have ha : a^2-a-1 = 0 := by
    dsimp [a]
    ring_nf
    linear_combination (1/4 : AlgebraicClosure ℚ) * hs
  let _ := dyadicBase_numberField z a hz ha
  obtain ⟨P,hP,hPv⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral
    (S := 𝓞 (dyadicBaseField z a)) dyadicPrime
  let v : HeightOneSpectrum (𝓞 (dyadicBaseField z a)) :=
    ⟨P,hP.isPrime, by
      intro h
      have ht : (2:ℤ) ∈ P.under ℤ := by
        rw [← hPv.over]
        exact Ideal.subset_span (by simp)
      rw [h] at ht
      simp [Ideal.under] at ht⟩
  let : v.asIdeal.LiesOver dyadicPrime := hPv
  obtain ⟨he,hf⟩ := dyadicBase_ef z a hz ha v hPv
  obtain ⟨hv,hsurj⟩ := dyadic_completion_scale v he
  exact ⟨z,a,hz,ha,v,hPv,he,hf,hv,hsurj⟩

#print axioms StrongRudin.Numeric.dyadicBase_ef
#print axioms StrongRudin.Numeric.dyadic_completion_scale
#print axioms StrongRudin.Numeric.exists_dyadic_base_completion

end
end StrongRudin.Numeric
