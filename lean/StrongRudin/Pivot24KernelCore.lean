import Lean

/- Algebraic kernel-output step of OpenAI's isolated pivot argument.
Only `Lean.Grind.CommRing` from Lean core is used in this standalone replay. -/
namespace StrongRudin.FixedPivot.Pivot24KernelCore

open Lean.Grind
universe u₁ u₂ u₃

variable {A : Type u₁} {H : Type u₂} {K : Type u₃}
variable [CommRing A] [CommRing H] [CommRing K]

/-- After an integral shear, the second layer is exactly the evaluated
integral span of the surviving pivot and the first-order remainder.
This asserts equality of output sets, not merely containment or a bound. -/
theorem sheared_kernel_output_iff
    (i : A → H) (e : H → K) (ζ k : A) (X Y : H)
    (iMul : ∀ a b, i (a * b) = i a * i b)
    (eAdd : ∀ a b, e (a + b) = e a + e b)
    (eMul : ∀ a b, e (a * b) = e a * e b)
    (eξ : e (i ζ) = 0)
    (cancelX : ∀ s : K, e X * s = 0 → s = 0)
    (ker : ∀ a : A, e (i a) = 0 → ∃ m : A, a = ζ * m)
    (evalUnique : ∀ q₁ q₂ : H, i ζ * q₁ = i ζ * q₂ → e q₁ = e q₂)
    (s : K) :
    (∃ (a b : A) (q : H), X * i (a + k * b) + i ζ * Y * i b = i ζ * q ∧ e q = s) ↔
      ∃ m n : A, e (X * i m + Y * i n) = s := by
  constructor
  · rintro ⟨a, b, q, hq, hs⟩
    have hz : e X * e (i (a + k * b)) = 0 := by
      have he := congrArg e hq
      rw [eAdd, eMul, eMul, eMul, eMul, eξ] at he
      grind
    obtain ⟨m, hm⟩ := ker _ (cancelX _ hz)
    have hg : i ζ * q = i ζ * (X * i m + Y * i b) := by
      rw [← hq, hm, iMul]
      grind
    exact ⟨m, b, (evalUnique _ _ hg).symm.trans hs⟩
  · rintro ⟨m, n, h⟩
    refine ⟨ζ * m - k * n, n, X * i m + Y * i n, ?_, h⟩
    have hm : ζ * m - k * n + k * n = ζ * m := by grind
    rw [hm, iMul]
    grind

/-- First branch: when the second constant bracket is divisible by the
shift bracket, the latter is the surviving pivot. -/
theorem shear_left
    (i : A → H) (ζ k a b : A) (U V D : H)
    (iAdd : ∀ a b, i (a + b) = i a + i b)
    (iMul : ∀ a b, i (a * b) = i a * i b)
    (h : V = U * i k) :
    U * i a + (V + i ζ * D) * i b =
      U * i (a + k * b) + i ζ * D * i b := by
  rw [h, iAdd, iMul]
  grind

/-- Reverse branch: the actual second column, including its first-order
part, is the pivot. Dropping that part gives the wrong new coefficient. -/
theorem shear_right
    (i : A → H) (ζ k a b : A) (U V D : H)
    (iAdd : ∀ a b, i (a + b) = i a + i b)
    (iMul : ∀ a b, i (a * b) = i a * i b)
    (h : U = V * i k) :
    U * i a + (V + i ζ * D) * i b =
      (V + i ζ * D) * i (b + k * a) + i ζ * (-(D * i k)) * i a := by
  rw [h, iAdd, iMul]
  grind

end StrongRudin.FixedPivot.Pivot24KernelCore
