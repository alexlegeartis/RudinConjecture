import Mathlib.NumberTheory.Padics.Hensel
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

open Polynomial
open scoped IntermediateField

namespace StrongRudin.Numeric
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- Hensel at zero for `Y²+Y-2t`, followed by `X=1+2Y`.
The usual square polynomial at 1 would require retaining the
factor `|2|²` in the Hensel hypothesis. -/
theorem dyadicInt_square_of_one_mod_eight (u : ℤ_[2])
    (hu : PadicInt.toZModPow (p:=2) 3 u = 1) :
    ∃ s : ℤ_[2], s^2=u := by
  have hker : u - 1 ∈ RingHom.ker (PadicInt.toZModPow (p:=2) 3) := by
    rw [RingHom.mem_ker, map_sub, hu, map_one, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at hker
  obtain ⟨t,ht⟩ := hker
  let F : (ℤ_[2])[X] := X^2+X-C (2*t)
  have hn : ‖F.aeval (0:ℤ_[2])‖ < ‖F.derivative.aeval (0:ℤ_[2])‖^2 := by
    have h₂ : ‖(2:ℤ_[2])‖ = (2:ℝ)⁻¹ := PadicInt.norm_p
    simp [F, norm_mul, h₂]
    have ht := PadicInt.norm_le_one t
    linarith
  obtain ⟨b,hb,-⟩ := hensels_lemma hn
  have hb' : b^2+b-2*t=0 := by simpa [F] using hb
  exact ⟨1+2*b,by linear_combination 4*hb' - ht⟩

private theorem unitClassZmod8 (x : ZMod 8) (hx : IsUnit x) :
    x = 1 ∨ x = -1 ∨ x = 5 ∨ x = -5 := by
  have hc := (ZMod.isUnit_iff_coprime x.val 8).mp
    (by simpa only [ZMod.natCast_zmod_val] using hx)
  have hv : x.val < 8 := ZMod.val_lt x
  have fx : ∀ n : ℕ, x.val = n → x = n := by
    intro n hn
    rw [← hn]
    exact (ZMod.natCast_zmod_val x).symm
  interval_cases h : x.val <;> norm_num [h] at hc
  · exact Or.inl (by simpa using fx 1 rfl)
  · right; right; right
    have q := fx 3 rfl
    exact q.trans (by decide)
  · exact Or.inr (Or.inr (Or.inl (by simpa using fx 5 rfl)))
  · right; left
    exact (fx 7 rfl).trans (by decide)

private def dyadicUnitFactor (c : ℤ) : Prop :=
  c=1 ∨ c = -1 ∨ c = 5 ∨ c = -5

private theorem dyadicInt_unit_adjustment (u : ℤ_[2]) (hu : IsUnit u) :
    ∃ c : ℤ, dyadicUnitFactor c ∧ ∃ s : ℤ_[2], s^2=u*c := by
  let f := PadicInt.toZModPow (p:=2) 3
  have hi : IsUnit (f u) := hu.map f
  rcases unitClassZmod8 (f u) hi with h|h|h|h
  · refine ⟨1,Or.inl rfl,dyadicInt_square_of_one_mod_eight _ ?_⟩
    change f (u * (1:ℤ_[2])) = 1
    rw [mul_one,h]
  · refine ⟨-1,Or.inr (Or.inl rfl),dyadicInt_square_of_one_mod_eight _ ?_⟩
    change f (u * ((-1:ℤ):ℤ_[2])) = 1
    rw [map_mul, map_intCast,h]
    decide
  · refine ⟨5,Or.inr (Or.inr (Or.inl rfl)),dyadicInt_square_of_one_mod_eight _ ?_⟩
    change f (u * ((5:ℤ):ℤ_[2])) = 1
    rw [map_mul, map_intCast,h]
    decide
  · refine ⟨-5,Or.inr (Or.inr (Or.inr rfl)),dyadicInt_square_of_one_mod_eight _ ?_⟩
    change f (u * ((-5:ℤ):ℤ_[2])) = 1
    rw [map_mul, map_intCast,h]
    decide

/-- The three dyadic square-class generators are represented by explicit polynomials
in the two generators. This is checked in any characteristic-zero field. -/
theorem dyadic_generator_squares {L : Type*} [Field L] (z a : L)
    (hz : z^4 = -1) (ha : a^2-a-1=0) :
    (z^2)^2 = -1 ∧ (z-z^3)^2 = 2 ∧ (2*a-1)^2 = 5 := by
  refine ⟨?_, ?_, ?_⟩
  · simpa only [← pow_mul] using hz
  · linear_combination (z^2-2)*hz
  · linear_combination 4*ha

private theorem coefficient_has_square_root {L : Type*} [Field L] (z a : L) (hz : z^4 = -1)
    (ha : a^2-a-1=0) {c : ℤ} (hc : dyadicUnitFactor c) :
    ∃ t:L, t^2=(c:L) := by
  obtain ⟨h₁,-,h₅⟩ := dyadic_generator_squares z a hz ha
  rcases hc with rfl|rfl|rfl|rfl
  · exact ⟨1,by simp⟩
  · exact ⟨z^2,by simpa using h₁⟩
  · exact ⟨2*a-1,by simpa using h₅⟩
  · exact ⟨z^2*(2*a-1),by rw [mul_pow,h₁,h₅]; norm_num⟩

/-- Every element of the actual `ℚ₂` becomes a square in any extension containing
these two explicitly specified generators. In particular this supplies all
of the square roots of rational inputs occurring in the dyadic base change. -/
theorem dyadic_roots_in_extension {L : Type*} [Field L] [Algebra ℚ_[2] L]
    (z a : L) (hz : z^4 = -1) (ha : a^2-a-1=0) (x : ℚ_[2]) :
    ∃ r:L, r^2=algebraMap ℚ_[2] L x := by
  by_cases hx : x = 0
  · exact ⟨0,by simp [hx]⟩
  let k := x.valuation
  have hnorm : ‖x * (2:ℚ_[2])^(-k)‖ = 1 := by
    have h₂ : ‖(2:ℚ_[2])‖ = (2:ℝ)⁻¹ := Padic.norm_p
    rw [norm_mul,norm_zpow,h₂,Padic.norm_eq_zpow_neg_valuation hx,inv_zpow]
    change (2:ℝ)^(-k) * ((2:ℝ)^(-k))⁻¹ = 1
    exact mul_inv_cancel₀ (zpow_ne_zero _ (by norm_num))
  let u : ℤ_[2] := ⟨x * (2:ℚ_[2])^(-k), hnorm.le⟩
  have hu : IsUnit u := PadicInt.isUnit_iff.mpr hnorm
  obtain ⟨c,hc,s,hs⟩ := dyadicInt_unit_adjustment u hu
  obtain ⟨t,ht⟩ := coefficient_has_square_root z a hz ha hc
  have hc' : (c:L) ≠ 0 := by
    rw [← map_intCast (algebraMap ℚ_[2] L)]
    exact (_root_.map_ne_zero _).2 (by rcases hc with rfl|rfl|rfl|rfl <;> norm_num)
  have hs' : (algebraMap ℚ_[2] L (s:ℚ_[2]))^2 =
      algebraMap ℚ_[2] L (u:ℚ_[2]) * (c:L) := by
    have eq := congrArg (fun y:ℤ_[2] => algebraMap ℚ_[2] L (y : ℚ_[2])) hs
    simpa only [PadicInt.coe_pow,PadicInt.coe_mul,PadicInt.coe_intCast,
      map_pow,map_mul,map_intCast] using eq
  have hfactor : x = (u:ℚ_[2]) * (2:ℚ_[2])^k := by
    change x = (x * (2:ℚ_[2])^(-k)) * (2:ℚ_[2])^k
    rw [mul_assoc,← zpow_add₀ (show (2:ℚ_[2]) ≠ 0 by norm_num),
      neg_add_cancel,zpow_zero,mul_one]
  obtain ⟨-,h₂,-⟩ := dyadic_generator_squares z a hz ha
  refine ⟨(algebraMap ℚ_[2] L (s:ℚ_[2]) / t) * (z-z^3)^k, ?_⟩
  have ht₂ : ((z-z^3)^k)^2 = (2:L)^k := by
    rw [← zpow_natCast,← zpow_mul,Int.mul_comm, zpow_mul]
    simp only [zpow_natCast,h₂]
  rw [hfactor,map_mul,map_zpow₀,map_ofNat,mul_pow,div_pow,hs',ht,ht₂]
  rw [mul_div_cancel_right₀ _ hc']

/-- Actual nested adjoin over `ℚ₂`, not a claim that adjoining the same two
elements to `ℚ` contains all global quadratic number fields. -/
theorem dyadic_roots_in_local_base {E : Type*} [Field E] [Algebra ℚ_[2] E]
    (z a : E) (hz : z^4 = -1) (ha : a^2-a-1 = 0) (x : ℚ_[2]) :
    ∃ r : ℚ_[2]⟮z⟯⟮a⟯, r^2 = algebraMap ℚ_[2] (ℚ_[2]⟮z⟯⟮a⟯) x := by
  let Z := algebraMap (ℚ_[2]⟮z⟯) (ℚ_[2]⟮z⟯⟮a⟯)
    (IntermediateField.AdjoinSimple.gen ℚ_[2] z)
  let A := IntermediateField.AdjoinSimple.gen (ℚ_[2]⟮z⟯) a
  apply dyadic_roots_in_extension Z A _ _ x
  · apply (ℚ_[2]⟮z⟯⟮a⟯).subtype.injective
    simpa [Z] using hz
  · apply (ℚ_[2]⟮z⟯⟮a⟯).subtype.injective
    change a^2-a-1=0
    exact ha

#print axioms StrongRudin.Numeric.dyadicInt_square_of_one_mod_eight
#print axioms StrongRudin.Numeric.dyadic_roots_in_local_base

end
end StrongRudin.Numeric
