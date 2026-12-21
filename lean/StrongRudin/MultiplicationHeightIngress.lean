import Lean

namespace StrongRudin.MultiplicationHeightIngress

/-- Homogeneous Bezout identities bound the integer content uniformly
over primitive input pairs, for any degree. -/
theorem content_divides_constant {x z F G B u v u' v' : Int} {d : Nat}
    (primitive : x.gcd z=1)
    (bx : u*F+v*G = B*x^d)
    (bz : u'*F+v'*G = B*z^d) :
    (F.gcd G:Int) ∣ B := by
  have df := Int.gcd_dvd_left F G
  have dg := Int.gcd_dvd_right F G
  have hx : (F.gcd G:Int) ∣ B*x^d := bx ▸ Int.dvd_add
    (Int.dvd_mul_of_dvd_right df) (Int.dvd_mul_of_dvd_right dg)
  have hz : (F.gcd G:Int) ∣ B*z^d := bz ▸ Int.dvd_add
    (Int.dvd_mul_of_dvd_right df) (Int.dvd_mul_of_dvd_right dg)
  have hp : (x^d).gcd (z^d)=1 := Int.pow_gcd_pow_of_gcd_eq_one primitive
  have g := Int.dvd_coe_gcd hx hz
  rw [Int.gcd_mul_left,hp,Nat.mul_one] at g
  exact Int.dvd_natAbs.mp g

/-- Compare the same coordinate obtained from [m] on the 64-orbit
and [64] on the m-orbit. Only a one-sided estimate for each map
is needed, with no limit or quadratic height construction. -/
theorem commuting_uniform {a b c : Nat → Int} {m : Nat} {D E : Int}
    (lower : ∀ n, (m:Int)^2*a n≤c n+D)
    (upper : ∀ n, c n≤4096*b n+E) :
    ∃ C : Int, ∀ n, (m:Int)^2*(3*a n)≤4096*(3*b n)+C := by
  refine ⟨3*(D+E),?_⟩
  intro n
  have l := lower n
  have u := upper n
  rw [← Int.mul_assoc, Int.mul_comm ((m:Int)^2) 3, Int.mul_assoc]
  omega

#print axioms content_divides_constant
#print axioms commuting_uniform
end StrongRudin.MultiplicationHeightIngress
