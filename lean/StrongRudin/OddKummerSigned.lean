import StrongRudin.Local
import Mathlib.Data.Int.GCD

namespace StrongRudin

/-- Signed-exponent Kummer rescaling in the actual compositum. `π`, `a`
and `u` can be taken to be the images of the base-field elements. -/
theorem oddKummerUnitRescale {F : Type*} [Field F]
    (π r a t u : F) (k : ℕ) (m j : ℤ) (hr0 : r ≠ 0)
    (hr : r^k = π) (ha : a = π^m * u)
    (ht : t^4 = a) (hd : j*4 = (k : ℤ)*m) :
    (t / r^j)^4 = u := by
  have hπ : (r^j)^4 = π^m := by
    calc
      (r^j)^4 = r^(j*4 : ℤ) := by rw [zpow_mul]; exact (zpow_natCast _ 4).symm
      _ = π^m := by rw [hd, zpow_mul, zpow_natCast, hr]
  have hu : π^m ≠ 0 := zpow_ne_zero _ (hr ▸ pow_ne_zero _ hr0)
  rw [div_pow, ht, hπ, ha, mul_comm, mul_div_cancel_right₀ _ hu]

/-- If the actual compatible integer-valued orders satisfy the reduced
Kummer equation, its denominator divides the relative ramification. -/
theorem oddKummerDenominator {k e x j : ℤ}
    (hg : Int.gcd k j = 1) (hord : k*x = e*j) : k ∣ e :=
  Int.dvd_of_dvd_mul_left_of_gcd_one ⟨x, hord.symm⟩ hg

#print axioms StrongRudin.oddKummerUnitRescale
#print axioms StrongRudin.oddKummerDenominator
end StrongRudin

