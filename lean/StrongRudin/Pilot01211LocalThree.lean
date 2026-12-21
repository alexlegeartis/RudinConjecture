import Lean
namespace StrongRudin.Quartet.Pilot01211.Finite

theorem pilotThreeOrderOneImpossibleCore (A Z Y : Int)
    (ha : A % 3 ≠ 0) (hz : Z % 3 ≠ 0)
    (h : Y*Y = A*(A+3*Z^2)*(3*A+20*Z^2)) : False := by
  have aa : A%3=1 ∨ A%3=2 := by omega
  have zz : Z%3=1 ∨ Z%3=2 := by omega
  have yy : Y%3=0 ∨ Y%3=1 ∨ Y%3=2 := by omega
  have hz2 : (Z^2)%3=1 := by
    rw [Int.pow_succ,Int.pow_one,Int.mul_emod]
    rcases zz with hz' | hz' <;> rw [hz'] <;> decide
  have hA : (A+3*Z^2)%3=A%3 := by
    rw [Int.add_emod, Int.mul_emod 3, show (3:Int)%3=0 by decide,
      Int.zero_mul, Int.zero_emod, Int.add_zero, Int.emod_emod]
  have hZ : (3*A+20*Z^2)%3=2 := by
    rw [Int.add_emod, Int.mul_emod 3, Int.mul_emod 20, hz2]
    simp
  have hh := congrArg (fun i : Int => i%3) h
  rw [Int.mul_emod Y Y, Int.mul_emod (A*(A+3*Z^2)), hZ,
    Int.mul_emod A (A+3*Z^2), hA] at hh
  rcases aa with ha' | ha' <;> rcases yy with hy' | hy' | hy' <;> rw [ha',hy'] at hh <;> exact absurd hh (by decide)

/-- The normalized congruence follows from the literal primitive projective equation
when X=3A and Y=3B; no square-class or Hilbert identity is assumed. -/
theorem pilotThreeProjectiveOrderOneImpossibleCore (A Z B : Int)
    (ha : A % 3 ≠ 0) (hz : Z % 3 ≠ 0)
    (h : (3*B)*(3*B) = (3*A)*(3*A+9*Z^2)*(3*A+20*Z^2)) : False := by
  apply pilotThreeOrderOneImpossibleCore A Z B ha hz
  have hl : (3*B)*(3*B) = 9*(B*B) := by grind
  have hr : (3*A)*(3*A+9*Z^2)*(3*A+20*Z^2) =
      9*(A*(A+3*Z^2)*(3*A+20*Z^2)) := by grind
  rw [hl,hr] at h
  omega

theorem pilotThreeLiteralPointOrderOneImpossibleCore (A Z Y : Int)
    (ha : A % 3 ≠ 0) (hz : Z % 3 ≠ 0)
    (h : Y*Y = (3*A)*(3*A+9*Z^2)*(3*A+20*Z^2)) : False := by
  have hh := congrArg (fun i : Int => i%3) h
  rw [Int.mul_emod Y Y, Int.mul_emod ((3*A)*(3*A+9*Z^2)),
    Int.mul_emod (3*A) (3*A+9*Z^2), Int.mul_emod 3 A] at hh
  simp at hh
  have yy : Y%3=0 ∨ Y%3=1 ∨ Y%3=2 := by omega
  have hy0 : Y%3=0 := by
    rcases yy with hy | hy | hy
    · exact hy
    · rw [hy] at hh
      exact absurd hh (by decide)
    · rw [hy] at hh
      exact absurd hh (by decide)
  have hy := Int.emod_add_mul_ediv Y 3
  rw [hy0,Int.zero_add] at hy
  apply pilotThreeProjectiveOrderOneImpossibleCore A Z (Y/3) ha hz
  rwa [hy]

#print axioms pilotThreeLiteralPointOrderOneImpossibleCore
#print axioms pilotThreeProjectiveOrderOneImpossibleCore
#print axioms pilotThreeOrderOneImpossibleCore
end StrongRudin.Quartet.Pilot01211.Finite

