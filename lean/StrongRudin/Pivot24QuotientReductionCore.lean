import Lean

namespace StrongRudin.FixedPivot.Pivot24QuotientReductionCore

open Lean.Grind
universe u v

variable {H : Type u} {K : Type v} [CommRing H] [CommRing K]

/-- Multiplication by the fixed nilpotent generator in H remembers exactly
the reduced coefficient. It need not remember the coefficient itself. -/
theorem xi_mul_eq_iff_reduction_eq
    (e : H → K) (ξ : H)
    (eSub : ∀ a b, e (a-b) = e a-e b) (eξ : e ξ = 0)
    (squareZero : ∀ a b : H, e a = 0 → e b = 0 → a*b = 0)
    (evaluatedUnique : ∀ a b : H, ξ*a = ξ*b → e a = e b)
    (a b : H) :
    ξ*a = ξ*b ↔ e a = e b := by
  refine ⟨evaluatedUnique a b, ?_⟩
  intro h
  have hz : e (a-b) = 0 := by rw [eSub, h]; grind
  have hmul := squareZero ξ (a-b) eξ hz
  grind

/-- The zero coefficient is precisely equality of the actual lift with
its selected bracket in the first-order quotient. An upstairs lift of a
zero coefficient need not itself be zero. -/
theorem lift_eq_bracket_iff_coefficient_zero
    (e : H → K) (ξ B L Z : H) (δ : K)
    (eZero : e 0 = 0)
    (eSub : ∀ a b, e (a-b) = e a-e b) (eξ : e ξ = 0)
    (squareZero : ∀ a b : H, e a = 0 → e b = 0 → a*b = 0)
    (evaluatedUnique : ∀ a b : H, ξ*a = ξ*b → e a = e b)
    (hL : L=B+ξ*Z) (hZ : e Z=δ) :
    L=B ↔ δ=0 := by
  have h := xi_mul_eq_iff_reduction_eq e ξ eSub eξ squareZero evaluatedUnique Z 0
  constructor
  · intro hb
    have hmul : ξ*Z=ξ*0 := by grind
    have he := h.mp hmul
    rwa [hZ,eZero] at he
  · intro hd
    have hmul := h.mpr (hZ.trans (hd.trans eZero.symm))
    grind

/-- Negative control: quotient multiplication cannot be cancelled in H. -/
def dualMul (a b : Int×Int) : Int×Int :=
  (a.1*b.1, a.1*b.2+a.2*b.1)

theorem cancellation_false_but_evaluation_equal :
    dualMul (0,1) (7,0) = dualMul (0,1) (7,3) ∧
      ((7,0) : Int×Int) ≠ (7,3) ∧ ((7,0) : Int×Int).1 = ((7,3) : Int×Int).1 := by
  decide

end StrongRudin.FixedPivot.Pivot24QuotientReductionCore
