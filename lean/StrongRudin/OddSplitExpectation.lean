import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace StrongRudin

abbrev RelativeTriple := Bool × Bool × Bool
abbrev OriginalSigns := Bool × RelativeTriple

/-- Separate the original reference bit from the three relative sign bits. -/
def relativeSignsEquiv : OriginalSigns ≃ Bool × RelativeTriple where
  toFun a := (a.1, Bool.xor a.1 a.2.1, Bool.xor a.1 a.2.2.1, Bool.xor a.1 a.2.2.2)
  invFun a := (a.1, Bool.xor a.1 a.2.1, Bool.xor a.1 a.2.2.1, Bool.xor a.1 a.2.2.2)
  left_inv := by
    rintro ⟨r,a,b,c⟩
    cases r <;> cases a <;> cases b <;> cases c <;> rfl
  right_inv := by
    rintro ⟨r,a,b,c⟩
    cases r <;> cases a <;> cases b <;> cases c <;> rfl

/-- With the reference fixed to false, exactly two other signs must be true. -/
def relSplit (a : RelativeTriple) : Bool :=
  (a.1 && a.2.1 && !a.2.2) || (a.1 && !a.2.1 && a.2.2) ||
    (!a.1 && a.2.1 && a.2.2)

theorem oddSplitCard :
    (Finset.univ.filter (fun a : RelativeTriple => relSplit a = true)).card = 3 ∧
    Fintype.card RelativeTriple = 8 := by decide

/-- The odd-prime range consequence at one fixed reference sign.
The lower bound on split configurations is the remaining geometric premise. -/
theorem oddSplitExpectation (w : RelativeTriple → ℝ) (u R : ℝ) (hR : 0 ≤ R)
    (nonneg : ∀ a, 0 ≤ w a) (split : ∀ a, relSplit a = true → 4*u-R ≤ w a) :
    (3/2 : ℝ) * (u-R/2) ≤ (∑ a : RelativeTriple, w a) / 8 := by
  let s := Finset.univ.filter (fun a : RelativeTriple => relSplit a = true)
  have hm : (∑ a ∈ s, (4*u-R)) ≤ ∑ a ∈ s, w a := by
    apply Finset.sum_le_sum
    intro a ha
    exact split a (Finset.mem_filter.mp ha).2
  have hc : s.card = 3 := oddSplitCard.1
  rw [Finset.sum_const, hc, nsmul_eq_mul] at hm
  have huu : (∑ a ∈ s, w a) ≤ ∑ a : RelativeTriple, w a :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => nonneg a)
  have hh := hm.trans huu
  norm_num at hh
  linarith

#print axioms StrongRudin.relativeSignsEquiv
#print axioms StrongRudin.oddSplitCard
#print axioms StrongRudin.oddSplitExpectation
end StrongRudin

