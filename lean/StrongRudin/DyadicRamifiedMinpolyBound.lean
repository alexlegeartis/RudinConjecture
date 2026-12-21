import StrongRudin.DyadicRamifiedDerivativeNormalization

namespace StrongRudin.Numeric.Concrete
open StrongRudin.FixedPivot IsDedekindDomain WithZero Polynomial Real
open scoped NumberField IntermediateField StrongRudin.FixedPivot.ActualCompletion
noncomputable section

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
  [Algebra K F] [IsScalarTower ℚ K F]
variable (u : HeightOneSpectrum (𝓞 K)) (v : NumberField.FinitePlace F)
  [v.maximalIdeal.asIdeal.LiesOver u.asIdeal]

attribute [local instance] baseAlgebra

local instance ramifiedPrime (v : NumberField.FinitePlace F) :
    Fact (ActualCompletion.prime v).Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩

local notation "L₀" => Bottom u
local notation "L" => Ambient v.maximalIdeal
local notation "C" => ActualCompletion.pC v
local notation "r" => ram u v.maximalIdeal

private theorem padic_nat_norm_exp_factorization
    (hp : ActualCompletion.prime v = 2) {n : ℕ} (hn : 0 < n) :
    ‖(n:C)‖ = Real.exp (-((n.factorization 2:ℕ):ℝ)*log 2) := by
  let p := ActualCompletion.prime v
  have hprime : p.Prime := GlobalFinitePlaces.rationalPrime_prime v
  have hn0 : (n:ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  calc
    ‖(n:C)‖ = ‖(n:ℚ_[p])‖ := by
      have H := PadicComplex.norm_extends' p (n:ℚ_[p])
      change ‖algebraMap ℚ_[p] C (n:ℚ_[p])‖ = _ at H
      rwa [map_natCast] at H
    _ = (p:ℝ) ^ (-(n.factorization p:ℤ)) := by
      rw [Padic.norm_eq_zpow_neg_valuation hn0,Padic.valuation_natCast,← n.factorization_def hprime]
    _ = Real.exp (-((n.factorization 2:ℕ):ℝ)*log 2) := by
      change (ActualCompletion.prime v:ℝ)^(-(n.factorization (ActualCompletion.prime v):ℤ)) = _
      rw [hp,← Real.rpow_intCast]
      norm_num only [Nat.cast_ofNat]
      rw [Real.rpow_def_of_pos (by norm_num : 0 < (2:ℝ))]
      push_cast
      ring

private theorem eval_mapped_derivative {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (q : A[X]) (x : B) :
    (q.map (algebraMap A B)).derivative.eval x = aeval x q.derivative := by
  rw [derivative_map,eval_map]
  rfl

set_option maxHeartbeats 340000 in
/-- On the actual ramified branch, the Cp norm of the derivative of the
uniformizer's minimal polynomial is at least that of the leading term.
Its normalized order is at most v₂(e)+(e−1)/(4e); no cancellation
between the distinct coefficient valuation classes is possible. -/
theorem chosen_ramified_minpoly_derivative_norm_lower
    (hp : ActualCompletion.prime v = 2)
    (hbase : bottomV (v:=u) 2 = WithZero.exp (-4:ℤ))
    {t₁ t₂ : L} (b : Selected (v:=u) t₁ t₂)
    (VU : Valuation L₀⟮b⟯ ℤᵐ⁰) (VT : Valuation (Selected (v:=u) t₁ t₂) ℤᵐ⁰)
    (pi : Selected (v:=u) t₁ t₂) {d e : ℕ}
    (he : 0 < e) (hde : r = d*e)
    (hT : ∀ x, selectedV (v:=u) t₁ t₂ x = VT x^d)
    (hU : ∀ x : L₀⟮b⟯,
      selectedV (v:=u) t₁ t₂ (algebraMap L₀⟮b⟯ (Selected (v:=u) t₁ t₂) x) = VU x^r)
    (hpi : VT pi = WithZero.exp (-1:ℤ))
    (hdeg : (minpoly L₀⟮b⟯ pi).natDegree = e) :
    Real.exp (-((e.factorization 2:ℝ)+((e:ℝ)-1)/(4*(e:ℝ)))*log 2) ≤
      ‖selectedToCp u v t₁ t₂ (aeval pi (minpoly L₀⟮b⟯ pi).derivative)‖ := by
  let T := Selected (v:=u) t₁ t₂
  let U := L₀⟮b⟯
  let j := selectedToCp u v t₁ t₂
  let : CharZero C :=
    (RingHom.charZero_iff (algebraMap (ActualCompletion.pQ v) C).injective).mp inferInstance
  let : CharZero T := (RingHom.charZero_iff j.injective).mpr inferInstance
  let Q := minpoly U pi
  let p := Q.map (algebraMap U T)
  have hQdeg : Q.natDegree = e := hdeg
  have hInt : IsIntegral U pi := by
    apply minpoly.ne_zero_iff.mp
    change Q ≠ 0
    intro h
    rw [h,natDegree_zero] at hQdeg
    omega
  have hQmon : Q.Monic := minpoly.monic hInt
  have hm : p.Monic := hQmon.map _
  have hPd : p.natDegree = e := (hQmon.natDegree_map _).trans hQdeg
  have scale (a : U) :
      (selectedV (v:=u) t₁ t₂ (algebraMap U T a)).log = (VU a).log*r := by
    rw [hU,WithZero.log_pow,Int.nsmul_eq_mul,mul_comm]
  have hCoeff (a : U) (ha : a ≠ 0) :
      ‖j (algebraMap U T a)‖ = Real.exp (((VU a).log:ℝ)/4*log 2) := by
    have H := unramifiedToCp_neglog u v hp hbase t₁ t₂ b VU scale ha
    change -log ‖j (algebraMap U T a)‖ = _ at H
    have pos : 0 < ‖j (algebraMap U T a)‖ :=
      norm_pos_iff.mpr ((map_ne_zero j).mpr ((map_ne_zero (algebraMap U T)).mpr ha))
    rw [← exp_log pos]
    congr 1
    linarith only [H]
  have raw : (selectedV (v:=u) t₁ t₂ pi).log * (e:ℤ) = -(r:ℤ) := by
    rw [hT,hpi,WithZero.log_pow,WithZero.log_exp,Int.nsmul_eq_mul,hde]
    push_cast
    ring
  have hp0 : pi ≠ 0 := (VT.ne_zero_iff).mp (hpi.trans_ne (by simp))
  have hNpi : ‖j pi‖ = Real.exp (-(1/(4*(e:ℝ)))*log 2) := by
    have H := selectedToCp_uniformizer_neglog u v hp hbase t₁ t₂ pi he raw
    change -log ‖j pi‖ = _ at H
    rw [← exp_log (norm_pos_iff.mpr ((map_ne_zero j).mpr hp0))]
    congr 1
    linarith only [H]
  let lead : ℝ := (e.factorization 2:ℝ)+((e:ℝ)-1)/(4*(e:ℝ))
  have hlead : ‖j ((p.natDegree:T)*pi^(p.natDegree-1))‖ =
      Real.exp (-lead*log 2) := by
    rw [hPd,map_mul,map_natCast,map_pow,norm_mul,norm_pow,
      padic_nat_norm_exp_factorization v hp he,hNpi,← Real.exp_nat_mul,← Real.exp_add]
    have cast : ((e-1:ℕ):ℝ) = (e:ℝ)-1 := by
      rw [Nat.cast_sub (Nat.one_le_of_lt he),Nat.cast_one]
    rw [cast]
    unfold lead
    congr 1
    ring
  have hterms (i : ℕ) (hs : i ∈ p.support) (hi : 0 < i) : ∃ a : ℤ,
      ‖j (p.coeff i*(i:T)*pi^(i-1))‖ =
        Real.exp (-((a:ℝ)/4+((i-1:ℕ):ℝ)/(4*p.natDegree))*log 2) := by
    let a := Q.coeff i*(i:U)
    have hceq : p.coeff i*(i:T) = algebraMap U T a := by
      simp only [p,a,coeff_map,map_mul,map_natCast]
    have hc : p.coeff i ≠ 0 := mem_support_iff.mp hs
    have hiU : (i:T) ≠ 0 := Nat.cast_ne_zero.mpr hi.ne'
    have ha : a ≠ 0 := (map_ne_zero (algebraMap U T)).mp
      (hceq ▸ mul_ne_zero hc hiU)
    refine ⟨-(VU a).log,?_⟩
    rw [hPd,hceq,map_mul,map_pow,norm_mul,norm_pow,hCoeff a ha,hNpi,
      ← Real.exp_nat_mul,← Real.exp_add]
    congr 1
    push_cast
    ring
  have H := dyadic_mapped_derivative_norm_lower j p hm (by rw [hPd]; exact he) pi lead hlead hterms
  have heval : p.derivative.eval pi = aeval pi Q.derivative := eval_mapped_derivative Q pi
  rw [heval] at H
  exact H

/-- Across all actual degrees e ≤ 16 the same derivative lower norm
is bounded uniformly by the precomputed sharp leading exponent 271/64. -/
theorem dyadic_ramified_derivative_uniform_norm_lower {e : ℕ} {N : ℝ}
    (he : 0 < e) (h16 : e ≤ 16)
    (H : Real.exp (-((e.factorization 2:ℝ)+((e:ℝ)-1)/(4*(e:ℝ)))*log 2) ≤ N) :
    Real.exp (-(271/64:ℝ)*log 2) ≤ N := by
  apply le_trans _ H
  exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (neg_le_neg (dyadic_leading_exponent_bound he h16)) (Real.log_nonneg (by norm_num)))

#print axioms StrongRudin.Numeric.Concrete.chosen_ramified_minpoly_derivative_norm_lower
#print axioms StrongRudin.Numeric.Concrete.dyadic_ramified_derivative_uniform_norm_lower

end
end StrongRudin.Numeric.Concrete
