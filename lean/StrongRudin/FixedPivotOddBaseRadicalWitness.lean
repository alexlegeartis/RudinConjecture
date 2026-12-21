import StrongRudin.FixedPivotGenuineSignedMinor
import StrongRudin.FixedPivotOddPlaceNormalization
namespace StrongRudin.FixedPivot
open IsDedekindDomain
theorem odd_base_radical_denominator {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (w : HeightOneSpectrum (NumberField.RingOfIntegers F))
    [w.asIdeal.LiesOver (rationalPrime p).asIdeal] {d : ℚ} (hd : d ≠ 0)
    {z : F} (hz : z^2 = algebraMap ℚ F d) (hodd : padicValRat p d % 2 = 1) :
    2 ∣ (rationalPrime p).asIdeal.ramificationIdx' w.asIdeal := by
  let e := ((rationalPrime p).asIdeal.ramificationIdx' w.asIdeal:ℤ)
  let V := w.valuation F
  have hn : z ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at hz
    exact hd (by simpa using hz.symm)
  have hv := finitePrime_rawExponent_rat (p:=p) w hd
  rw [← hz,pow_two,rawExponent_mul V hn hn] at hv
  change rawExponent V z+rawExponent V z=e*padicValRat p d at hv
  let k := padicValRat p d / 2
  have hk : padicValRat p d = 2*k+1 := by omega
  have H : e=2*(rawExponent V z-e*k) := by rw [hk] at hv; nlinarith only [hv]
  have dv : (2:ℤ) ∣ e := ⟨_,H⟩
  exact Int.natCast_dvd.mp dv
/-- Strip the entire even valuation from a base radical, yielding an
actual unit-radical generator in the very same simple subextension. -/
theorem odd_base_radical_unit_scale {F : Type*} [Field F] [CharZero F]
    {p : ℕ} [Fact p.Prime] {d : ℚ} (hd : d ≠ 0) (hEven : padicValRat p d % 2 = 0)
    {z : F} (hz : z^2=(d:F)) :
    ∃ (c u : ℚ) (y : F), c≠0 ∧ y=(c:F)*z ∧ y^2=(u:F) ∧ padicValRat p u=0 := by
  let k := -(padicValRat p d / 2)
  let c := (p:ℚ)^k
  have hp : (p:ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hc : c ≠ 0 := zpow_ne_zero _ hp
  have hcV : padicValRat p c=k := by
    unfold c
    rw [padicValRat.zpow,padicValRat.self (Fact.out : p.Prime).one_lt,mul_one]
  refine ⟨c,c^2*d,(c:F)*z,hc,rfl,?_,?_⟩
  · rw [mul_pow,hz]
    push_cast
    rfl
  · rw [padicValRat.mul (pow_ne_zero _ hc) hd,padicValRat.pow,hcV]
    dsimp [k]
    omega

#print axioms odd_base_radical_unit_scale
#print axioms odd_base_radical_denominator
end StrongRudin.FixedPivot
