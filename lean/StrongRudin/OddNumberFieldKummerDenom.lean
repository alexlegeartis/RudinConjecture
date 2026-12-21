import StrongRudin.UniformizerRadicalRamification
import StrongRudin.OddKummerSigned
import Mathlib.RingTheory.DedekindDomain.Different
open scoped NumberField
set_option synthInstance.maxHeartbeats 800
set_option maxHeartbeats 24000
namespace StrongRudin
open NumberField IsDedekindDomain WithZero

/-- The denominator is forced by the actual equation at the chosen prime. -/
theorem oddNumberFieldKummerDenom
    {K T : Type*} [Field K] [Field T] [NumberField K] [NumberField T] [Algebra K T]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 T))
    [w.asIdeal.LiesOver v.asIdeal]
    (k : ℕ) (d j : ℤ) (hd : d ≠ 0) (hk : (4:ℤ) = d*k)
    (hg : Int.gcd (k:ℤ) j = 1)
    (a : K) (t : T) (ht : t^4 = algebraMap K T a)
    (hm : -(v.valuation K a).log = d*j) :
    k ∣ w.asIdeal.ramificationIdx (𝓞 K) := by
  let e := v.asIdeal.ramificationIdx' w.asIdeal
  have heq : e = w.asIdeal.ramificationIdx (𝓞 K) :=
    Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot
  have hv := v.valuation_liesOver T w a
  rw [← ht, map_pow] at hv
  have h := congrArg WithZero.log hv
  simp only [WithZero.log_pow, nsmul_eq_mul] at h
  have h' : (k:ℤ) * (-(w.valuation T t).log) = (e:ℤ)*j := by
    apply mul_left_cancel₀ hd
    calc
      d * ((k:ℤ) * (-(w.valuation T t).log)) =
        - (4 * (w.valuation T t).log) := by rw [← mul_assoc, ← hk]; ring
      _ = (e:ℤ) * (-(v.valuation K a).log) := by
        rw [mul_neg]
        exact congrArg Neg.neg h.symm
      _ = d * ((e:ℤ)*j) := by rw [hm]; ring
  have hdiv := oddKummerDenominator hg h'
  rw [← heq]
  exact Int.natCast_dvd_natCast.mp hdiv

#print axioms StrongRudin.oddNumberFieldKummerDenom
end StrongRudin
