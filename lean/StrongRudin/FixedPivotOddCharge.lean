import StrongRudin.Local
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators

namespace StrongRudin.FixedPivot.OddCharge

inductive Label
  | ordinary | zero | one | pole
  deriving DecidableEq

/-- Absolute ramification index in the tame fourth-root branch model.
This finite model takes the local ramification rule as mathematical input. -/
def raiseIndex (w e : ℕ) : ℕ := e*4 / Nat.gcd 4 (w*e)

theorem raiseIndex_mod (w e : ℕ) :
    raiseIndex w e = raiseIndex (w%4) e := by
  unfold raiseIndex
  rw [Nat.gcd_rec 4 (w*e),Nat.gcd_rec 4 (w%4*e)]
  have m : (w*e)%4 = (w%4*e)%4 := by
    conv_lhs => rw [Nat.mul_mod]
    conv_rhs => rw [Nat.mul_mod,Nat.mod_mod]
  rw [m]

private theorem raiseIndex_values (w e : ℕ) (he : e=1 ∨ e=2) :
    raiseIndex w e = 1 ∨ raiseIndex w e = 2 ∨ raiseIndex w e = 4 := by
  rw [raiseIndex_mod]
  have lt := Nat.mod_lt w (by decide : 0 < (4:ℕ))
  rcases (show w%4=0 ∨ w%4=1 ∨ w%4=2 ∨ w%4=3 by omega) with z|z|z|z <;>
    rcases he with rfl|rfl <;> rw [z] <;> decide

private theorem raiseIndex_even_values (w e : ℕ) (he : e=1 ∨ e=2) :
    raiseIndex (2*w) e = 1 ∨ raiseIndex (2*w) e = 2 := by
  rw [raiseIndex_mod]
  have lt := Nat.mod_lt (2*w) (by decide : 0 < (4:ℕ))
  rcases (show (2*w)%4=0 ∨ (2*w)%4=2 by omega) with z|z <;>
    rcases he with rfl|rfl <;> rw [z] <;> decide

private theorem raiseIndex_four_one {w : ℕ} (h : 4 ∣ w) :
    raiseIndex w 1 = 1 := by
  unfold raiseIndex
  rw [Nat.mul_one,Nat.gcd_eq_left h]

/-- Costs are in quarter units: ordinary index 1/2/4 costs 0/2/3.
Marks use the two exact cutoffs in the fixed-pivot text. -/
def ordCost (e : ℕ) : ℕ := 4-4/e

def markZero (w : ℕ) : ℕ := if w < 8 then 4 else 0
def markOther (w : ℕ) : ℕ := if w < 16 then 4 else 0

/-- Sum over four equally likely leaves of the LAST fourth root. -/
def lastFour (lab : Label) (w e : ℕ) : ℕ :=
  match lab with
  | .ordinary => 4*ordCost e
  | .zero | .pole => 4*ordCost (raiseIndex w e)
  | .one => 2*markZero w + 2*markOther (2*w)

/-- Sum over all sixteen equally likely leaves, for a fixed initial label.
All fourth roots are counted, even when they have the same label and order. -/
def twoStep (lab : Label) (w e : ℕ) : ℕ :=
  match lab with
  | .ordinary => 4*lastFour .ordinary 0 e
  | .zero | .pole => 4*lastFour .ordinary 0 (raiseIndex w e)
  | .one => 2*lastFour .zero w e + lastFour .one (2*w) e + lastFour .pole (2*w) e

private theorem ordCost_raised_le (w e : ℕ) (he : e=1 ∨ e=2) :
    ordCost (raiseIndex w e) ≤ 3 := by
  rcases raiseIndex_values w e he with h|h|h <;> rw [h] <;> decide

private theorem ordCost_raised_even_le (w e : ℕ) (he : e=1 ∨ e=2) :
    ordCost (raiseIndex (2*w) e) ≤ 2 := by
  rcases raiseIndex_even_values w e he with h|h <;> rw [h] <;> decide

private theorem mark_bounds (w : ℕ) : markZero w ≤ 4 ∧ markOther w ≤ 4 := by
  simp only [markZero,markOther]
  split <;> split <;> decide

/-- In quarter units over sixteen leaves, bound 48 is mean loss ≤3/4.
It holds for EVERY integral w and every initial label, not a sampled range. -/
theorem twoStep_integral_le (lab : Label) (w e : ℕ) (he : e=1 ∨ e=2) :
    twoStep lab w e ≤ 48 := by
  have ordinary : ordCost e ≤ 2 := by
    rcases he with h|h <;> rw [h] <;> decide
  have normal := ordCost_raised_le w e he
  have doubled := ordCost_raised_even_le w e he
  have zero := (mark_bounds (2*w)).1
  have other := (mark_bounds (2*(2*w))).2
  cases lab <;> simp only [twoStep,lastFour] <;> omega

/-- At e=1 and a positive width divisible by four, all ordinary terminal
charges vanish and every terminal mark reaches its 8 or 16 cutoff. -/
theorem twoStep_unramified_four_dvd_zero (lab : Label) {w : ℕ} (hw : 0 < w)
    (div : 4 ∣ w) : twoStep lab w 1 = 0 := by
  have wide : 4 ≤ w := Nat.le_of_dvd hw div
  have dem : 4 ∣ 2*w := dvd_mul_of_dvd_right div 2
  have zeroOff : ¬ 2*w < 8 := by omega
  have otherOff : ¬ 2*(2*w) < 16 := by omega
  cases lab <;> simp [twoStep,lastFour,raiseIndex_four_one div,
    raiseIndex_four_one dem,ordCost,markZero,markOther,zeroOff,otherOff]

/-- The nonmark at width zero pays no loss for e=1 and exactly 1/2
for e=2 in this conservative charge model. -/
theorem zero_width_cost : twoStep .ordinary 0 1 = 0 ∧ twoStep .ordinary 0 2 = 32 := by
  decide +kernel

end StrongRudin.FixedPivot.OddCharge

#print axioms StrongRudin.FixedPivot.OddCharge.twoStep_integral_le
#print axioms StrongRudin.FixedPivot.OddCharge.twoStep_unramified_four_dvd_zero
#print axioms StrongRudin.FixedPivot.OddCharge.zero_width_cost
namespace StrongRudin.FixedPivot.OddCharge

abbrev SignFrame := Fin 4 → Bool

def equalEdge (s : SignFrame) (i j : Fin 4) : ℕ := if s i = s j then 1 else 0

def range3 (a b c : ℕ) : ℕ := max a (max b c)-min a (min b c)

def equalRange (s : SignFrame) : ℕ :=
  range3 (equalEdge s 0 1 + equalEdge s 2 3)
    (equalEdge s 0 2 + equalEdge s 1 3) (equalEdge s 0 3 + equalEdge s 1 2)

private theorem eq_range_cases (s : SignFrame) : equalRange s = 0 ∨ equalRange s = 2 := by
  revert s
  decide +kernel

/-- Only the zero-remainder branch, not the lower mean width. When the live
minor orders are exactly 2u on equal residual signs and zero on opposite
signs, none of the sixteen order/sign cases can produce a dirty width. -/
theorem clean_orders_range (s : SignFrame) (u : ℕ) (v : Fin 4 → Fin 4 → ℕ)
    (clean : ∀ i j, v i j = (2*u)*equalEdge s i j) :
    let w := range3 (v 0 1+v 2 3) (v 0 2+v 1 3) (v 0 3+v 1 2)
    w=0 ∨ w=4*u := by
  dsimp only
  simp only [clean,← Nat.mul_add,range3,Nat.mul_max_mul_left,Nat.mul_min_mul_left,← Nat.mul_sub]
  have c := eq_range_cases s
  unfold equalRange range3 at c
  rcases c with h|h <;> rw [h] <;> omega

/-- Once the actual valuation branch is identified with the clean pattern
and with unramified input, its finite charge is identically zero. -/
theorem clean_unramified_loss_zero (s : SignFrame) (u : ℕ)
    (v : Fin 4 → Fin 4 → ℕ) (lab : Label)
    (clean : ∀ i j, v i j = (2*u)*equalEdge s i j)
    (w : ℕ) (order : w = range3 (v 0 1+v 2 3) (v 0 2+v 1 3) (v 0 3+v 1 2))
    (ordinary : w=0 → lab = .ordinary) : twoStep lab w 1 = 0 := by
  rcases (show w=0 ∨ w=4*u by rw [order]; exact clean_orders_range s u v clean) with h|h
  · rw [ordinary h,h]
    exact zero_width_cost.1
  · by_cases z : w=0
    · rw [ordinary z,z]
      exact zero_width_cost.1
    · exact twoStep_unramified_four_dvd_zero lab (by omega) ⟨u,h⟩

end StrongRudin.FixedPivot.OddCharge

#print axioms StrongRudin.FixedPivot.OddCharge.clean_orders_range
#print axioms StrongRudin.FixedPivot.OddCharge.clean_unramified_loss_zero
namespace StrongRudin.FixedPivot.OddCharge
open Finset

/-- Flip exactly one of the four fair residual signs. -/
def flip (i : Fin 4) (s : SignFrame) : SignFrame := Function.update s i (!s i)

private theorem flip_twice (i : Fin 4) (s : SignFrame) : flip i (flip i s) = s := by
  funext j
  by_cases eq : j=i
  · subst j
    simp [flip]
  · simp [flip,Function.update_of_ne,eq]

def flipEquiv (i : Fin 4) : SignFrame ≃ SignFrame :=
  {toFun := flip i, invFun := flip i, left_inv := flip_twice i, right_inv := flip_twice i}

/-- The factor-pair valuation equality pays both subtractions exactly.
The lower bounds prevent saturation of truncated natural subtraction. -/
theorem one_pair_complement_after_clean_charge (m m' u collision : ℕ) (coalesces : Bool)
    (pair : m+m' = 2*u+collision)
    (lo : (if coalesces then 2*u else 0) ≤ m)
    (lo' : (if !coalesces then 2*u else 0) ≤ m') :
    m-(if coalesces then 2*u else 0) + (m'-(if !coalesces then 2*u else 0)) = collision := by
  cases coalesces <;> simp at lo lo' ⊢ <;> omega

private theorem cardinal_signs : Fintype.card SignFrame = 16 := by
  rw [Fintype.card_pi]
  simp

/-- In the actual minor identity, a flip of one edge endpoint interchanges
the plus and minus factors. The exact valuation complement is an input
here. This proves the half factor over all 16 signs, not a random test. -/
theorem sum_from_pair_flip (edgeEndpoint : Fin 4) (f : SignFrame → ℕ) (collision : ℕ)
    (pair : ∀ s, f s + f (flip edgeEndpoint s) = collision) :
    (∑ s, f s) = 8*collision := by
  have inv : (∑ s, f (flip edgeEndpoint s)) = ∑ s, f s :=
    (flipEquiv edgeEndpoint).sum_comp f
  have both : (∑ s, (f s + f (flip edgeEndpoint s))) = 16*collision := by
    calc
      (∑ s, (f s + f (flip edgeEndpoint s))) = ∑ _s : SignFrame, collision :=
        Finset.sum_congr rfl fun s _ => pair s
      _ = _ := by
        rw [Finset.sum_const, Finset.card_univ, cardinal_signs, nsmul_eq_mul]
        rfl
  rw [Finset.sum_add_distrib,inv] at both
  omega

/-- Edgewise flip complements, then sum across the same six actual pairs.
No independence between the errors of different pairs is needed. -/
theorem sum_remainders_from_flips {ι : Type*} [Fintype ι]
    (endpoint : ι → Fin 4) (rem : ι → SignFrame → ℕ) (collision : ι → ℕ)
    (pair : ∀ i s, rem i s + rem i (flip (endpoint i) s) = collision i) :
    (∑ s, ∑ i, rem i s) = 8*(∑ i, collision i) := by
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ =>
    sum_from_pair_flip (endpoint i) (rem i) (collision i) (pair i)

/-- Conditional finite charge count, for fixed ordering of the four hits.
The dirty cap is provided by twoStep_integral_le; the clean bound is a
separate ingress hypothesis for the actual valuation branch. Each sign
carries 16 leaves, each charged in quarter units, so the denominator is
1024. This does not identify any valuation, index, or local field. -/
theorem finite_sign_loss_count {ι : Type*} [Fintype ι]
    (endpoint : ι → Fin 4) (rem : ι → SignFrame → ℕ) (collision : ι → ℕ)
    (r : ℕ) (cost : SignFrame → ℕ)
    (pair : ∀ i s, rem i s + rem i (flip (endpoint i) s) = collision i)
    (dirtyCap : ∀ s, cost s ≤ 48)
    (cleanCap : ∀ s, (∑ i, rem i s) = 0 → cost s ≤ 32*r) :
    (∑ s, cost s) ≤ 512*r + 384*(∑ i, collision i) := by
  have point (s : SignFrame) : cost s ≤ 32*r+48*(∑ i, rem i s) := by
    by_cases zero : (∑ i, rem i s) = 0
    · simpa only [zero,Nat.mul_zero,Nat.add_zero] using cleanCap s zero
    · have h := dirtyCap s
      omega
  calc
    (∑ s, cost s) ≤ ∑ s, (32*r+48*(∑ i, rem i s)) :=
      Finset.sum_le_sum fun s _ => point s
    _ = _ := by
      rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,cardinal_signs,nsmul_eq_mul,
        ← Finset.mul_sum, sum_remainders_from_flips endpoint rem collision pair]
      ring

end StrongRudin.FixedPivot.OddCharge

#print axioms StrongRudin.FixedPivot.OddCharge.sum_from_pair_flip
#print axioms StrongRudin.FixedPivot.OddCharge.sum_remainders_from_flips
#print axioms StrongRudin.FixedPivot.OddCharge.one_pair_complement_after_clean_charge
#print axioms StrongRudin.FixedPivot.OddCharge.finite_sign_loss_count
