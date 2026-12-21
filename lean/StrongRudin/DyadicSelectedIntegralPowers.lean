import StrongRudin.DyadicIntegralPowerBasis
import StrongRudin.DyadicIntegralResiduePowers

namespace StrongRudin.Numeric
open Polynomial WithZero IsLocalRing
open scoped IntermediateField
noncomputable section

/-- The power expansions on both rings in the same selected small tower.
All valuations and the uniformizer come from a single actual splice. -/
def SelectedIntegralPowers
    {K T : Type*} [Field K] [Field T] [Algebra K T]
    (V : Valuation K ℤᵐ⁰) (W : Valuation T ℤᵐ⁰)
    (b : W.valuationSubring) (r f : ℕ) : Prop :=
  let U := K⟮(b:T)⟯
  ∃ (VU : Valuation U ℤᵐ⁰) (VT : Valuation T ℤᵐ⁰) (π : T) (d e : ℕ),
    0 < d ∧ 0 < e ∧ e ≤ 16 ∧ r = d*e ∧
    (∀ x : T, W x = VT x^d) ∧
    (∀ a : U, W (algebraMap U T a) = VU a^r) ∧
    (∀ a : U, VT (algebraMap U T a) = VU a^e) ∧ VT π = exp (-1:ℤ) ∧
    (minpoly U π).natDegree = e ∧
    VU ((minpoly U π).coeff 0) = exp (-1:ℤ) ∧
    (∀ i < e, VU ((minpoly U π).coeff i) < 1) ∧
    (∀ x : W.valuationSubring, ∃! c : Fin e → VU.valuationSubring,
      (x:T) = ∑ i, algebraMap U T (c i:U) * π^i.val) ∧
    ∀ y : VU.valuationSubring, ∃ c : Fin f → V.valuationSubring,
      ((y:U):T) = ∑ i, algebraMap K T (c i:K) * (b:T)^i.val

/-- Attach the integral power expansions to the already constructed
unramified generator, normalized valuations and uniformizer. -/
theorem selected_integral_powers_of_splice
    {K T : Type*} [Field K] [Field T] [Algebra K T] [FiniteDimensional K T]
    (V : Valuation K ℤᵐ⁰) (W : Valuation T ℤᵐ⁰)
    (r : ℕ) (hr : r ≠ 0) (hscale : ∀ x : K, W (algebraMap K T x) = V x^r)
    [Algebra V.valuationSubring W.valuationSubring]
    [IsLocalHom (algebraMap V.valuationSubring W.valuationSubring)]
    (compat : ∀ a : V.valuationSubring,
      (algebraMap V.valuationSubring W.valuationSubring a : T) = algebraMap K T (a:K))
    (hdeg : Module.finrank K T ≤ 16)
    (b : W.valuationSubring) (P : V.valuationSubring[X]) (mon : P.Monic)
    (hmp : P.map (residue V.valuationSubring) =
      minpoly (ResidueField V.valuationSubring) (residue W.valuationSubring b))
    (hroot : aeval b P = 0)
    (data : ActualUniformizerSplice (K:=K) W b r) :
    SelectedIntegralPowers V W b r P.natDegree := by
  let U := K⟮(b:T)⟯
  obtain ⟨VU,VT,π,w,d,e,hUraw,hd,he,hde,hsU,hsT,hT,hU,hw,hπ,hres,lin,span,hfin,hmin,hmin₀,hcoef⟩ :=
    data
  have h16 : e ≤ 16 := by
    have D := Module.finrank_dvd_finrank_left K U T
    rw [hfin] at D
    exact (Nat.le_of_dvd Module.finrank_pos D).trans hdeg
  have intBase (a : K) (ha : W (algebraMap K T a) ≤ 1) : V a ≤ 1 := by
    rw [hscale] at ha
    apply (pow_le_pow_iff_left₀ zero_le zero_le hr).mp
    rwa [one_pow]
  refine ⟨VU,VT,π,d,e,hd,he,h16,hde,hT,hUraw,hU,hπ,hmin,hmin₀,hcoef,?_,?_⟩
  · intro x
    have hx : VT (x:T) ≤ 1 := by
      have H : W (x:T) ≤ 1 := x.property
      rw [hT] at H
      apply (pow_le_pow_iff_left₀ zero_le zero_le hd.ne').mp
      rwa [one_pow]
    exact integral_uniformizer_expansion VU VT π e hπ hU lin span ⟨x,hx⟩
  · intro y
    have hy : W ((y:U):T) ≤ 1 := by
      change W (algebraMap U T (y:U)) ≤ 1
      rw [hUraw]
      exact pow_le_one₀ zero_le y.property
    exact integral_residue_lift_power_expansion V W compat intBase b P mon hmp hroot y hy

#print axioms StrongRudin.Numeric.selected_integral_powers_of_splice

namespace Concrete
open StrongRudin.FixedPivot IsDedekindDomain
open scoped NumberField

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F]
  [Algebra K F] [IsScalarTower ℚ K F]
variable {v : HeightOneSpectrum (𝓞 K)} {w : HeightOneSpectrum (𝓞 F)}
  [w.asIdeal.LiesOver v.asIdeal]

attribute [local instance] baseAlgebra

/-- Both integral power expansions on the actual same indexed dyadic
ratio tower, without changing representatives or adjoining any new field. -/
theorem selectedIntegralPowers
    {t₁ t₂ z₂ : Ambient w}
    (hbase : (bottomV (v:=v)) 2 = exp (-4:ℤ))
    (data : DyadicActualRatioTower (K:=Bottom v) t₁ t₂ z₂) :
    let V := bottomV (v:=v)
    let W := selectedV (v:=v) t₁ t₂
    let A := V.valuationSubring
    let B := W.valuationSubring
    let j := algebraMap (Bottom v) (Selected (v:=v) t₁ t₂)
    let r := ram v w
    let i := integerLocalMap V W j r (selected_valuation_pow t₁ t₂)
    let _ : Algebra A B := i.toAlgebra
    let _ : IsLocalHom (algebraMap A B) := integerLocalMap_isLocal V W j r
      (ram_ne_zero v w) (selected_valuation_pow t₁ t₂)
    ∃ (P : A[X]) (b : B), P.Monic ∧ aeval b P = 0 ∧ IsUnit (aeval b P.derivative) ∧
      P.map (residue A) = minpoly (ResidueField A) (residue B b) ∧
      (ResidueField A)⟮residue B b⟯ = ⊤ ∧
      SelectedIntegralPowers V W b r P.natDegree := by
  let K0 := Bottom v
  let T := Selected (v:=v) t₁ t₂
  let V := bottomV (v:=v)
  let W := selectedV (v:=v) t₁ t₂
  let A := V.valuationSubring
  let B := W.valuationSubring
  let r := ram v w
  have hr := ram_ne_zero v w
  have hscale := selected_valuation_pow (v:=v) t₁ t₂
  let i := integerLocalMap V W (algebraMap K0 T) r hscale
  let : Algebra A B := i.toAlgebra
  let : IsLocalHom (algebraMap A B) :=
    integerLocalMap_isLocal V W (algebraMap K0 T) r hr hscale
  let : FiniteDimensional K0 T := data.finiteDimensional
  obtain ⟨P,b,mon,root,unit,hmp,hgen,-,splice⟩ := selectedUniformizer hbase data
  exact ⟨P,b,mon,root,unit,hmp,hgen,
    selected_integral_powers_of_splice V W r hr hscale (fun _ => rfl)
      data.degree_le b P mon hmp root splice⟩

#print axioms StrongRudin.Numeric.Concrete.selectedIntegralPowers

end Concrete
end
end StrongRudin.Numeric
