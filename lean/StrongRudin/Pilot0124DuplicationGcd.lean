import Lean

namespace StrongRudin.Quartet.Pilot0124.DuplicationGcd

def top (x z : Int) : Int := (x*x-12*z*z)^2
def bot (x z : Int) : Int := 4*x*z*(x+2*z)*(x+6*z)

/-- Homogeneous Bézout certificates for the duplication map. -/
theorem denominator_bound_z (x z : Int) :
    (-12*x^2*z-64*x*z^2+64*z^3)*top x z +
    (3*x^3-8*x^2*z-60*x*z^2+192*z^3)*bot x z = 9216*z^7 := by
  unfold top bot
  grind

theorem denominator_bound_x (x z : Int) :
    (-108*z^2*x-48*z*x^2+4*x^3)*top x z +
    (324*z^3-72*z^2*x-45*z*x^2+12*x^3)*bot x z = 4*x^7 := by
  unfold top bot
  grind

private def bin (a b : Int) : Int :=
  a^6+13*a^5*b+78*a^4*b^2+286*a^3*b^3+715*a^2*b^4+1287*a*b^5+1716*b^6

private theorem split_power (a b : Int) :
    (a+b)^13=a^7*bin a b+b^7*bin b a := by
  unfold bin
  grind

/-- For a primitive input the duplication coordinates have a common
divisor of at most 9216; x and z may have either sign or be zero. -/
theorem common_dvd_9216 {x z u v D : Int} (bezout : u*x+v*z=1)
    (a : D ∣ top x z) (b : D ∣ bot x z) : D ∣ (9216:Int) := by
  have dz : D ∣ 9216*z^7 := by
    rw [←denominator_bound_z]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right a) (Int.dvd_mul_of_dvd_right b)
  have dx : D ∣ 4*x^7 := by
    rw [←denominator_bound_x]
    exact Int.dvd_add (Int.dvd_mul_of_dvd_right a) (Int.dvd_mul_of_dvd_right b)
  have dx' : D ∣ 9216*x^7 := by
    have h : D ∣ 2304 * (4*x^7) := Int.dvd_mul_of_dvd_right dx
    rwa [←Int.mul_assoc] at h
  have E : (9216:Int) =
      (9216*x^7)*(u^7*bin (u*x) (v*z)) +
      (9216*z^7)*(v^7*bin (v*z) (u*x)) := by
    have h := congrArg (fun k : Int => k*9216) (split_power (u*x) (v*z))
    rw [bezout] at h
    grind
  rw [E]
  exact Int.dvd_add (Int.dvd_mul_of_dvd_left dx') (Int.dvd_mul_of_dvd_left dz)

end StrongRudin.Quartet.Pilot0124.DuplicationGcd

#print axioms StrongRudin.Quartet.Pilot0124.DuplicationGcd.common_dvd_9216

namespace StrongRudin.Quartet.Pilot0124.DuplicationGcd

theorem duplication_gcd_le {x z u v : Int} (bezout : u*x+v*z=1) :
    Int.gcd (top x z) (bot x z) ≤ 9216 := by
  have a := Int.gcd_dvd_left (top x z) (bot x z)
  have b := Int.gcd_dvd_right (top x z) (bot x z)
  exact Nat.le_of_dvd (by decide) (Int.natCast_dvd_natCast.mp (common_dvd_9216 bezout a b))

end StrongRudin.Quartet.Pilot0124.DuplicationGcd

#print axioms StrongRudin.Quartet.Pilot0124.DuplicationGcd.duplication_gcd_le
