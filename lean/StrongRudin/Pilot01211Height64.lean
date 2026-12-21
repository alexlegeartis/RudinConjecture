import StrongRudin.Pilot01211Core
import StrongRudin.Pilot01211HeightBits

namespace StrongRudin.Quartet.Pilot01211.Height64
open StrongRudin.Quartet.Pilot01211
def x64 := Core.exactDbl Core.x32

set_option maxRecDepth 100000 in
theorem height64 : (max x64.1 x64.2).log2 = 3982 := by decide +kernel

theorem heightLawsOfUniformError {a b : Nat → Int} {m : Nat} {A B C : Int}
    (ha : ∀ n, (4:Int)^n*A+24 ≤ 3*a n)
    (hb : ∀ n, 3*b n ≤ (4:Int)^n*B)
    (rel : ∀ n, (m:Int)^2*(3*a n) ≤ 4096*(3*b n)+C) :
    (m:Int)^2*A ≤ 4096*B := by
  by_cases hc : (m:Int)^2*A ≤ 4096*B
  · exact hc
  have h : 4096*B < (m:Int)^2*A := by omega
  let n := C.toNat
  have power_pos (k : Nat) : (0:Int)<4^k := Int.pow_pos (by decide)
  have grow (k : Nat) : (k:Int)+1≤4^k := by
    induction k with
    | zero => decide
    | succ k ih =>
      rw [Int.pow_succ]
      have hp := power_pos k
      omega
  have hx : (0:Int) ≤ (m:Int)^2 := Int.pow_nonneg (by omega)
  have h₁ := Int.mul_le_mul_of_nonneg_left (ha n) hx
  have h₂ := Int.mul_le_mul_of_nonneg_left (hb n) (show (0:Int)≤4096 by decide)
  have h₃ := rel n
  have h₄ := Int.mul_le_mul_of_nonneg_left (show 4096*B+1 ≤ (m:Int)^2*A by omega) (show (0:Int) ≤ 4^n by have hpos := power_pos n; omega)
  have h₅ : C+1 ≤ (n:Int)+1 := by
    dsimp [n]
    omega
  simp only [Int.mul_add, ←Int.mul_assoc] at h₁ h₂ h₄
  simp only [←Int.mul_assoc] at h₃
  have swap (a b c : Int) : a*b*c=b*a*c := by ac_rfl
  rw [swap ((m:Int)^2) (4^n) A] at h₁
  rw [swap 4096 (4^n) B] at h₂
  have hg := grow n
  have h₆ := Int.mul_nonneg hx (show (0:Int)≤24 by decide)
  omega

private theorem sq_mono {L m : Int} (h : L≤m) (hL : 0≤L) : L^2≤m^2 := by
  have hm : 0≤m := Int.le_trans hL h
  have ht : L*L≤m*m := Int.le_trans
    (Int.mul_le_mul_of_nonneg_right h hL) (Int.mul_le_mul_of_nonneg_left h hm)
  simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using ht

theorem caps_from_64_lower (m : Nat) (b : Int)
    (h : (m:Int)^2*11922 ≤ 4096*(3*b+24)) :
    (b≤4600 → m≤68) ∧ (b≤4274 → m≤66) := by
  constructor
  · intro hb
    by_cases good : m≤68
    · exact good
    have hsq := sq_mono (show (69:Int)≤m by omega) (by decide)
    omega
  · intro hb
    by_cases good : m≤66
    · exact good
    have hsq := sq_mono (show (67:Int)≤m by omega) (by decide)
    omega

/-- Starter is the 64th abscissa. The remaining algebraic ingress is
the uniform comparison of the actual doubled orbits, not a finite test. -/
theorem odd_caps_of_heightTraces {a b : Nat → Int} {m : Nat}
    (seed : a 0=3982)
    (stepA : ∀ n, 4*a n≤a (n+1)+24 ∧ a (n+1)≤4*a n+24)
    (stepB : ∀ n, 4*b n≤b (n+1)+24 ∧ b (n+1)≤4*b n+24)
    (bounded : ∃ C : Int, ∀ n, (m:Int)^2*(3*a n) ≤ 4096*(3*b n)+C)
    (odd : m%2=1) :
    (b 0≤4600 → m≤67) ∧ (b 0≤4274 → m≤65) := by
  obtain ⟨C,rel⟩ := bounded
  have ha (n : Nat) : (4:Int)^n*11922+24 ≤ 3*a n := by
    have t := (Pilot0124.HeightTelescope.telescope a 24 24 stepA n).1
    rw [seed,show (3:Int)*3982-24=11922 by decide] at t
    omega
  have hb (n : Nat) : 3*b n ≤ (4:Int)^n*(3*b 0+24) := by
    have t := (Pilot0124.HeightTelescope.telescope b 24 24 stepB n).2
    omega
  have cap := caps_from_64_lower m (b 0) (heightLawsOfUniformError ha hb rel)
  constructor
  · intro small
    have := cap.1 small
    omega
  · intro small
    have := cap.2 small
    omega

#print axioms odd_caps_of_heightTraces
#print axioms height64
#print axioms heightLawsOfUniformError
#print axioms caps_from_64_lower
end StrongRudin.Quartet.Pilot01211.Height64
