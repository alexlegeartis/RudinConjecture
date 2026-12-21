import StrongRudin.ThirdProjective

/-! The same physical roots at the four positions provide nonzero
coordinates, and their rational comparison is exactly the core m=3 test. -/
namespace StrongRudin.ThirdShortModel.IntSource

open ThirdEarlyRecords Quartet

theorem actual_sq_nonzero {K : Nat} (D : IntSource K) (i : Fin K) :
    D.x i ≠ 0 := by
  intro hz
  have h : Int.gcd ((D.x i)^2) D.stepZ=1 := by
    rw [D.hit i,Int.gcd_add_mul_left_left]
    exact D.primitive
  rw [show (D.x i)^2=0 by simp [hz],Int.gcd_zero_left] at h
  change 4*D.Q=1 at h
  have := D.positive
  omega

theorem physical_square_at {K : Nat} (D : IntSource K) (P : NormalizedAt D.n)
    {i : Fin K} {t : Nat}
    (hi : (D.n i : Int)=(D.n P.pivot : Int)+P.e*(P.g:Int)*(t:Int)) :
    (D.x i)^2 = D.pivotSq P+(P.e*(P.g:Int)*D.stepZ)*(t:Int) := by
  rw [D.hit i,hi,pivotSq,D.hit P.pivot]
  grind

theorem flag_of_rational_identity {K : Nat} (D : IntSource K) (P : NormalizedAt D.n)
    (e : let T := D.thirdPair P
      (T.1:Rat) = (D.hitNumerator P:Rat)/(D.pivotSq P:Rat)*(T.2:Rat)) :
    D.projectiveThirdFlag P = true := by
  have H : D.pivotSq P ≠ 0 := by have := D.pivot_pos P; omega
  have hn : (D.pivotSq P:Rat) ≠ 0 := fun h => H (Rat.intCast_eq_zero_iff.mp h)
  apply decide_eq_true
  change D.pivotSq P*(D.thirdPair P).1 = D.hitNumerator P*(D.thirdPair P).2
  apply Rat.intCast_inj.mp
  simp only [Rat.intCast_mul]
  dsimp only at e
  rw [e]
  grind

end StrongRudin.ThirdShortModel.IntSource

#print axioms StrongRudin.ThirdShortModel.IntSource.actual_sq_nonzero
#print axioms StrongRudin.ThirdShortModel.IntSource.physical_square_at
#print axioms StrongRudin.ThirdShortModel.IntSource.flag_of_rational_identity
