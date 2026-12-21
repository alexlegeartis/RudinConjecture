import StrongRudin.LocalJetBoundedIntegers
import Mathlib.Algebra.Polynomial.Derivative

namespace StrongRudin.FixedPivot.FontaineSource
open FontaineBridge SpectralPaper Polynomial WithZero
open scoped NumberField IntermediateField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
local notation "P[" v "]" => NumberFieldWeights.p v
local instance unramJetPrime (v : V F) : Fact P[v].Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local instance unramJetNonunit (v : V F) : Fact (¬ IsUnit (P[v] : 𝓞_ℂ_[P[v]])) :=
  ⟨cpInt_prime_nonunit P[v]⟩

variable {v : V F} {E : Type*} [Field E] [Algebra ℚ_[P[v]] E]
variable (J : LocalJet v E)

private theorem first_zero_bound {d : CpAt v} (h : J.IsFirst (0:E) d) : ‖d‖ ≤ 1 :=
  J.first_padicInt_integral (0:ℤ_[P[v]]) (by simpa only [map_zero] using h)

private def PointGood (x dx : E) (δ : CpAt v) (M : ℝ) : Prop :=
  ‖J.emb x‖ ≤ 1 ∧
    ∀ z : CpAt v, J.IsFirst x z → ‖z-J.emb dx*δ‖ ≤ M

private def TaylorGood {A : Type*} [CommRing A] [Algebra A E]
    (t : E) (δ : CpAt v) (M : ℝ) (q : A[X]) : Prop :=
  PointGood J (aeval t q) (aeval t q.derivative) δ M

private theorem taylorGood_of_values {A : Type*} [CommRing A] [Algebra A E]
    {t : E} {δ : CpAt v} {M : ℝ} {q : A[X]} {x dx : E}
    (hx : aeval t q = x) (hdx : aeval t q.derivative = dx)
    (h : PointGood J x dx δ M) : TaylorGood J t δ M q := by
  unfold TaylorGood
  rwa [hx,hdx]

private theorem normAdd {M : ℝ} {a b : CpAt v} (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) :
    ‖a+b‖ ≤ M :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

private theorem normMul {M : ℝ} {a b : CpAt v} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ M) :
    ‖a*b‖ ≤ M := by
  rw [norm_mul]
  simpa only [one_mul] using mul_le_mul ha hb (norm_nonneg _) (zero_le_one)

private theorem taylorGood_const {A : Type*} [CommRing A] [Algebra A E]
    {t : E} {δ : CpAt v} {M : ℝ} {hM : 1≤M} {a : A}
    (hc : algebraMap A E a ∈ J.boundedIntegers M hM) :
    TaylorGood J t δ M (C a) := by
  refine ⟨by simpa only [aeval_C] using hc.1,?_⟩
  intro z hz
  simp only [derivative_C,map_zero,zero_mul,sub_zero]
  exact hc.2 z (by simpa only [aeval_C] using hz)

private theorem taylorGood_add {A : Type*} [CommRing A] [Algebra A E]
    {t : E} {δ : CpAt v} {M : ℝ} (hM : 1≤M) {p q : A[X]}
    (hp : TaylorGood J t δ M p) (hq : TaylorGood J t δ M q) :
    TaylorGood J t δ M (p+q) := by
  refine ⟨?_,?_⟩
  · simp only [map_add]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le hp.1 hq.1)
  · intro z hz
    obtain ⟨a,ha⟩ := J.first_exists (aeval t p) hp.1
    obtain ⟨b,hb⟩ := J.first_exists (aeval t q) hq.1
    have d := J.first_add_integral_defect ha hb (by simpa only [map_add] using hz)
    simp only [map_add]
    rw [show z-(J.emb (aeval t p.derivative)+J.emb (aeval t q.derivative))*δ =
      (z-a-b)+(a-J.emb (aeval t p.derivative)*δ)+(b-J.emb (aeval t q.derivative)*δ) by ring]
    exact normAdd (v:=v) (normAdd (v:=v) (d.trans hM) (hp.2 a ha)) (hq.2 b hb)

private theorem first_horner_error_rearrange {R : Type*} [CommRing R]
    (z x y a dx δ : R) :
    z-(dx*y+x)*δ = (z-x*δ-y*a)+y*(a-dx*δ) := by ring

private theorem first_horner_error {x t : E} {a δ z dx : CpAt v} {M : ℝ}
    (hM : 1≤M) (ht : ‖J.emb t‖≤1)
    (ha : J.IsFirst x a) (hδ : J.IsFirst t δ) (hz : J.IsFirst (x*t) z)
    (hax : ‖a-dx*δ‖≤M) :
    ‖z-(dx*J.emb t+J.emb x)*δ‖≤M := by
  have d := J.first_mul_integral_defect ha hδ hz
  rw [first_horner_error_rearrange]
  exact normAdd (v:=v) (d.trans hM) (normMul (v:=v) ht hax)

private theorem eval_horner_derivative {A R : Type*} [CommRing A] [CommRing R]
    [Algebra A R] (p : A[X]) (t : R) :
    aeval t (p*X).derivative = aeval t p.derivative*t+aeval t p := by
  rw [derivative_mul, derivative_X, mul_one, map_add, map_mul, aeval_X]

private theorem pointGood_horner {x dx t : E} {δ : CpAt v} {M : ℝ}
    (hM : 1≤M) (ht : ‖J.emb t‖≤1) (hδ : J.IsFirst t δ) (hp : PointGood J x dx δ M) :
    PointGood J (x*t) (dx*t+x) δ M := by
  have hxn : ‖J.emb x‖≤1 := hp.1
  have hn : ‖J.emb (x*t)‖ = ‖J.emb x‖*‖J.emb t‖ :=
    (congrArg (fun z : CpAt v => ‖z‖) (J.emb.map_mul x t)).trans (norm_mul _ _)
  refine ⟨hn.le.trans (mul_le_one₀ hxn (norm_nonneg _) ht),?_⟩
  intro z hz
  obtain ⟨a,ha⟩ := J.first_exists x hxn
  have hx : ‖a-J.emb dx*δ‖ ≤ M := hp.2 a ha
  have hM' : ‖z-(J.emb dx*J.emb t+J.emb x)*δ‖≤M :=
    first_horner_error J hM ht ha hδ hz hx
  have hmap : J.emb (dx*t+x) = J.emb dx*J.emb t+J.emb x :=
    (J.emb.map_add (dx*t) x).trans
      (congrArg (fun u : CpAt v => u+J.emb x) (J.emb.map_mul dx t))
  exact (congrArg (fun u : CpAt v => ‖z-u*δ‖) hmap).le.trans hM'

private theorem taylorGood_mul_X {A : Type*} [CommRing A] [Algebra A E]
    {t : E} {δ : CpAt v} {M : ℝ} (hM : 1≤M) {p : A[X]}
    (ht : ‖J.emb t‖≤1) (hδ : J.IsFirst t δ) (hp : TaylorGood J t δ M p) :
    TaylorGood J t δ M (p*X) :=
  taylorGood_of_values J (show aeval t (p*X) = aeval t p*t by rw [map_mul,aeval_X])
    (eval_horner_derivative p t) (pointGood_horner J hM ht hδ hp)

private theorem taylorGood_of_coeffs {A : Type*} [CommRing A] [Algebra A E]
    {t : E} {δ : CpAt v} {M : ℝ} (hM : 1≤M)
    (ht : ‖J.emb t‖≤1) (hδ : J.IsFirst t δ)
    (hc : ∀ a : A, algebraMap A E a ∈ J.boundedIntegers M hM)
    (q : A[X]) : TaylorGood J t δ M q := by
  refine Polynomial.induction_on (motive:=TaylorGood J t δ M) q
    (fun a => taylorGood_const J (hc a))
    (fun _ _ hp hq => taylorGood_add J hM hp hq) ?_
  intro n a H
  rw [pow_succ,← mul_assoc]
  exact taylorGood_mul_X J hM ht hδ H

/-- For the unit-derivative Hensel equation, a bound on the first
coefficients of the integral base ring also bounds its root, with no loss.
The polynomial calculation uses the literal first-coefficient defects. -/
theorem LocalJet.unit_derivative_root_mem_bounded
    {A : Type*} [CommRing A] [Algebra A E] (M : ℝ) (hM : 1 ≤ M)
    {t : E} (ht : ‖J.emb t‖ ≤ 1)
    (hc : ∀ a : A, algebraMap A E a ∈ J.boundedIntegers M hM)
    (Q : A[X]) (root : aeval t Q = 0)
    (u : ‖J.emb (aeval t Q.derivative)‖ = 1) :
    t ∈ J.boundedIntegers M hM := by
  refine ⟨ht,?_⟩
  intro δ hδ
  obtain ⟨d0,hd0⟩ := J.first_exists (0:E) (by simp)
  have hv : ‖d0-J.emb (aeval t Q.derivative)*δ‖ ≤ M :=
    (taylorGood_of_coeffs J hM ht hδ hc Q).2 d0 (by simpa only [root] using hd0)
  have h : ‖J.emb (aeval t Q.derivative)*δ‖ ≤ M := by
    rw [show J.emb (aeval t Q.derivative)*δ = d0+ -(d0-J.emb (aeval t Q.derivative)*δ) by ring]
    exact normAdd (v:=v) ((first_zero_bound J hd0).trans hM) (by simpa only [norm_neg] using hv)
  simpa only [norm_mul,u,one_mul] using h

/-- Without a unit derivative, the same exact calculation controls the
product of the derivative and the first coefficient. -/
theorem LocalJet.root_derivative_product_bound
    {A : Type*} [CommRing A] [Algebra A E] (M : ℝ) (hM : 1 ≤ M)
    {t : E} (ht : ‖J.emb t‖ ≤ 1)
    (hc : ∀ a : A, algebraMap A E a ∈ J.boundedIntegers M hM)
    (Q : A[X]) (root : aeval t Q = 0)
    {δ : CpAt v} (hδ : J.IsFirst t δ) :
    ‖J.emb (aeval t Q.derivative)‖ * ‖δ‖ ≤ M := by
  obtain ⟨d0,hd0⟩ := J.first_exists (0:E) (by simp)
  have hv : ‖d0-J.emb (aeval t Q.derivative)*δ‖ ≤ M :=
    (taylorGood_of_coeffs J hM ht hδ hc Q).2 d0 (by simpa only [root] using hd0)
  rw [← norm_mul,
      show J.emb (aeval t Q.derivative)*δ =
        d0+ -(d0-J.emb (aeval t Q.derivative)*δ) by ring]
  exact normAdd (v:=v) ((first_zero_bound J hd0).trans hM) (by simpa only [norm_neg] using hv)

/-- A lower bound for the ordinary polynomial derivative converts the
product estimate to a bound on the first coefficient of the root. -/
theorem LocalJet.root_derivative_mem_bounded
    {A : Type*} [CommRing A] [Algebra A E] (M B : ℝ) (hM : 1 ≤ M)
    (hMB : M ≤ B) {t : E} (ht : ‖J.emb t‖ ≤ 1)
    (hc : ∀ a : A, algebraMap A E a ∈ J.boundedIntegers M hM)
    (Q : A[X]) (root : aeval t Q = 0)
    (lower : M ≤ ‖J.emb (aeval t Q.derivative)‖ * B) :
    t ∈ J.boundedIntegers B (hM.trans hMB) := by
  refine ⟨ht,?_⟩
  intro δ hδ
  have H := J.root_derivative_product_bound M hM ht hc Q root hδ
  have hn : 0 < ‖J.emb (aeval t Q.derivative)‖ := by
    have hprod : 0 < ‖J.emb (aeval t Q.derivative)‖ * B :=
      (zero_lt_one.trans_le hM).trans_le lower
    exact pos_of_mul_pos_left hprod ((zero_le_one.trans hM).trans hMB)
  by_contra! hnB
  exact (not_lt_of_ge (H.trans lower)) (mul_lt_mul_of_pos_left hnB hn)

#print axioms StrongRudin.FixedPivot.FontaineSource.LocalJet.root_derivative_product_bound
#print axioms StrongRudin.FixedPivot.FontaineSource.LocalJet.root_derivative_mem_bounded

#print axioms StrongRudin.FixedPivot.FontaineSource.LocalJet.unit_derivative_root_mem_bounded

end
end StrongRudin.FixedPivot.FontaineSource
 
namespace StrongRudin.FixedPivot.FontaineSource
open FontaineBridge SpectralPaper Polynomial WithZero
open scoped NumberField IntermediateField
noncomputable section
variable {F : Type*} [Field F] [NumberField F]
local notation "P[" v "]" => NumberFieldWeights.p v
local instance affineJetPrime (v : V F) : Fact P[v].Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local instance affineJetNonunit (v : V F) : Fact (¬ IsUnit (P[v] : 𝓞_ℂ_[P[v]])) :=
  ⟨cpInt_prime_nonunit P[v]⟩
variable {v : V F} {E : Type*} [Field E] [Algebra ℚ_[P[v]] E]

theorem LocalJet.first_polynomial_error (J : LocalJet v E)
    {A : Type*} [CommRing A] [Algebra A E]
    {t : E} {δ d : CpAt v} (ht : ‖J.emb t‖ ≤ 1) (hδ : J.IsFirst t δ)
    (hc : ∀ a : A, algebraMap A E a ∈ J.boundedIntegers 1 le_rfl)
    (q : A[X]) (hd : J.IsFirst (aeval t q) d) :
    ‖d-J.emb (aeval t q.derivative)*δ‖ ≤ 1 :=
  (taylorGood_of_coeffs J le_rfl ht hδ hc q).2 d hd

theorem LocalJet.first_quadratic_chart_errors (J : LocalJet v E)
    {t : E} {dt da db : CpAt v} (ht : ‖J.emb t‖ ≤ 1) (hδ : J.IsFirst t dt)
    (hc : ∀ a : ℤ, algebraMap ℤ E a ∈ J.boundedIntegers 1 le_rfl)
    (ha : J.IsFirst (2*(t^2+1)) da) (hb : J.IsFirst ((t+1)^2) db) :
    ‖da-4*J.emb t*dt‖ ≤ 1 ∧ ‖db-2*(J.emb t+1)*dt‖ ≤ 1 := by
  have p : aeval t (2*(X^2+1):ℤ[X]) = 2*(t^2+1) := by simp [map_ofNat]
  have q : aeval t ((X+1)^2:ℤ[X]) = (t+1)^2 := by simp
  have p' : aeval t (derivative (2*(X^2+1):ℤ[X])) = 4*t := by
    simp [derivative_mul, derivative_pow, map_ofNat]; ring
  have q' : aeval t (derivative ((X+1)^2:ℤ[X])) = 2*(t+1) := by
    simp [derivative_pow, map_ofNat]
  have h₁ := J.first_polynomial_error ht hδ hc (2*(X^2+1):ℤ[X]) (p ▸ ha)
  have h₂ := J.first_polynomial_error ht hδ hc ((X+1)^2:ℤ[X]) (q ▸ hb)
  rw [p', map_mul, map_ofNat] at h₁
  rw [q', map_mul, map_ofNat, map_add, map_one] at h₂
  exact ⟨h₁,h₂⟩

theorem LocalJet.first_affine_chart_defect (J : LocalJet v E)
    {t s : E} {dt ds da db : CpAt v} (ht : ‖J.emb t‖ ≤ 1) (hδ : J.IsFirst t dt)
    (hc : ∀ a : ℤ, algebraMap ℤ E a ∈ J.boundedIntegers 1 le_rfl)
    (ha : J.IsFirst (2*(t^2+1)) da) (hb : J.IsFirst ((t+1)^2) db)
    (hs : J.IsFirst s ds) (eqn : (t+1)^2*s = 2*(t^2+1))
    (hAi : ‖J.emb (2*(t^2+1))‖≤1) (hBi : ‖J.emb ((t+1)^2)‖≤1) :
    ‖(J.emb t+1)^4*ds-4*((J.emb t)^2-1)*dt‖ ≤ 1 := by
  obtain ⟨hae,hbe⟩ := J.first_quadratic_chart_errors ht hδ hc ha hb
  have hprod := J.first_mul_integral_defect hb hs (eqn ▸ ha)
  have hE := congrArg J.emb eqn
  simp only [map_mul,map_pow,map_add,map_one,map_ofNat] at hE hprod hAi hBi
  let T := J.emb t
  let B := (T+1)^2
  let A := 2*(T^2+1)
  change B*J.emb s=A at hE
  have e : (T+1)^4*ds-4*(T^2-1)*dt =
      B*(da-4*T*dt)-A*(db-2*(T+1)*dt)-B*(da-B*ds-J.emb s*db) := by
    dsimp only [B,A] at hE ⊢
    linear_combination -db*hE
  have h₁ := normMul (v:=v) hBi hae
  have h₂ := normMul (v:=v) hAi hbe
  have h₃ := normMul (v:=v) hBi hprod
  change ‖(T+1)^4*ds-4*(T^2-1)*dt‖≤1
  rw [e,sub_eq_add_neg,sub_eq_add_neg]
  exact normAdd (v:=v) (normAdd (v:=v) h₁ (by simpa only [norm_neg] using h₂))
    (by simpa only [norm_neg] using h₃)

#print axioms LocalJet.first_affine_chart_defect
#print axioms LocalJet.first_quadratic_chart_errors
#print axioms LocalJet.first_polynomial_error
end
end StrongRudin.FixedPivot.FontaineSource
