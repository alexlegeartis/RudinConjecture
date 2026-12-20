import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

namespace StrongRudin

noncomputable def oddPairOrder (u a b g : ℝ) (s t : Bool) : ℝ :=
  if s = t then 2*u + g - (a+b)/2 else (a+b)/2

/-- Pointwise odd width on a split, including nonzero incident exponents.
The three entries correspond precisely to C1,C2,C3 in the manuscript. -/
theorem oddFixedPivotSplitWidth (u : ℝ) (a : Fin 4 → ℝ) (g : Fin 4 → Fin 4 → ℝ)
    (h01 : 0 ≤ g 0 1) (h02 : 0 ≤ g 0 2) (h03 : 0 ≤ g 0 3)
    (h12 : 0 ≤ g 1 2) (h13 : 0 ≤ g 1 3) (h23 : 0 ≤ g 2 3)
    (b c d : Bool)
    (split : (b = true ∧ c = true ∧ d = false) ∨
      (b = true ∧ c = false ∧ d = true) ∨ (b = false ∧ c = true ∧ d = true)) :
    let v := fun i j s t => oddPairOrder u (a i) (a j) (g i j) s t
    let x := v 0 1 false b + v 2 3 c d
    let y := v 0 2 false c + v 1 3 b d
    let z := v 0 3 false d + v 1 2 b c
    4*u - (a 0+a 1+a 2+a 3) ≤ max x (max y z) - min x (min y z) := by
  dsimp only
  let v := fun i j s t => oddPairOrder u (a i) (a j) (g i j) s t
  let x := v 0 1 false b + v 2 3 c d
  let y := v 0 2 false c + v 1 3 b d
  let z := v 0 3 false d + v 1 2 b c
  change _ ≤ max x (max y z) - min x (min y z)
  have hxy : x-y ≤ max x (max y z)-min x (min y z) :=
    sub_le_sub (le_max_left _ _) ((min_le_right _ _).trans (min_le_left _ _))
  have hyx : y-x ≤ max x (max y z)-min x (min y z) :=
    sub_le_sub ((le_max_left _ _).trans (le_max_right _ _)) (min_le_left _ _)
  have hzx : z-x ≤ max x (max y z)-min x (min y z) :=
    sub_le_sub ((le_max_right _ _).trans (le_max_right _ _)) (min_le_left _ _)
  rcases split with ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · apply le_trans _ hzx
    simp [x,z,v,oddPairOrder]
    linarith
  · apply le_trans _ hyx
    simp [x,y,v,oddPairOrder]
    linarith
  · apply le_trans _ hxy
    simp [x,y,v,oddPairOrder]
    linarith

#print axioms StrongRudin.oddFixedPivotSplitWidth
end StrongRudin

