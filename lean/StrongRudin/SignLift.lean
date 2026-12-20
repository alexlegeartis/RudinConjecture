import Mathlib.Tactic.Ring

/-! The six polynomial columns of the determinant. Everything is integral.
The scalar on the sign column is a unit at every selected odd prime. -/
namespace StrongRudin

def liftPoly (a t : ℤ) : ℤ :=
  256*a^5 - 128*a^4*t + 96*a^3*t^2 - 80*a^2*t^3 + 70*a*t^4 - 63*t^5

/-- Substitute either signed root for b. The right hand side has a zero
of order at least six at x = b, without any division. -/
theorem lift_identity (x b : ℤ) :
    256*b^11 - x * liftPoly (b^2) (x^2-b^2) =
    (x-b)^6 * (256*b^5 + 843*b^4*x + 1218*b^3*x^2 +
      938*b^2*x^3 + 378*b*x^4 + 63*x^5) := by
  unfold liftPoly
  ring

/-- At a hit t = q*n, x * liftPoly a t is an integral combination of
the six columns x*n^j. One congruence modulo d gains five more powers. -/
theorem sign_lift {x b s a t d : ℤ} (hs : s = 1 ∨ s = -1)
    (ha : b^2 = a) (hx : x^2 = a + t) (hd : d ∣ x-s*b) :
    d^6 ∣ (256*b^11)*s - x * liftPoly a t := by
  have he : (s*b)^2 = a := by rcases hs with rfl|rfl <;> simpa using ha
  have hu : 256*(s*b)^11 = (256*b^11)*s := by rcases hs with rfl|rfl <;> ring
  have h := lift_identity x (s*b)
  rw [hu, he, hx, add_sub_cancel_left] at h
  rw [h]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hd 6) _

end StrongRudin
