import StrongRudin.Pilot0124CoordinateDescent

/-! The physical generator T is not twice an affine point. This is
the arithmetic leaf of the named group-side not-a-double premise. -/
namespace StrongRudin.Quartet.Pilot0124.TorsionReduction

open LocalDescent

theorem no_rational_square_two (x : Rat) : x^2≠2 := by
  intro eq
  have den : (x.den:Int)≠0 := by have := x.den_nz; omega
  have denSq : (x.den:Int)*(x.den:Int)≠0 := Int.mul_ne_zero den den
  have hf : Rat.divInt (x.num*x.num) ((x.den:Int)*(x.den:Int)) = Rat.divInt 2 1 := by
    calc
      _=(Rat.divInt x.num x.den)*(Rat.divInt x.num x.den) := by rw [Rat.divInt_mul_divInt]
      _=x*x := by rw [Rat.num_divInt_den]
      _=x^2 := by grind
      _=2 := eq
      _=_ := by decide +kernel
  have prod := (Rat.divInt_eq_divInt_iff denSq (by decide : (1:Int)≠0)).mp hf
  have need : x.num*x.num=2*((x.den:Int)*(x.den:Int)) := by simpa only [Int.mul_one] using prod
  have h := square_two_forces_even need
  have dx : (2:Int)∣x.num := Int.dvd_of_emod_eq_zero h.1
  have dz : (2:Int)∣(x.den:Int) := Int.dvd_of_emod_eq_zero h.2
  have dis := Nat.dvd_gcd (show 2∣x.num.natAbs from Int.natAbs_dvd_natAbs.mpr dx)
    (Int.ofNat_dvd.mp dz)
  rw [show Nat.gcd x.num.natAbs x.den=1 from x.reduced] at dis
  exact (by decide : ¬ (2:Nat)∣1) dis

/-- At X=2 there is no tangent doubling chart, whatever the
putative signed output ordinate. -/
theorem generator_not_double_chart (Y : Rat) : ¬DoubleChart 2 Y := by
  rintro ⟨x,y,m,yn,curve,line,coord,_⟩
  have cf := tangent_square x y m 2 curve line coord
  have den : 2*y≠0 := fun h => (Rat.mul_eq_zero.mp h).elim (by decide) yn
  let r := (x^2-12)/(2*y)
  have rr : r*(2*y)=x^2-12 := Rat.div_mul_cancel den
  have q : (r^2-2)*(2*y)^2=0 := by grind
  have nz : (2*y)^2≠0 := by
    rw [show (2*y)^2=(2*y)*(2*y) by grind]
    intro h
    exact (Rat.mul_eq_zero.mp h).elim den den
  have same := (Rat.mul_eq_zero.mp q).resolve_right nz
  exact no_rational_square_two r (by grind)

end StrongRudin.Quartet.Pilot0124.TorsionReduction

#print axioms StrongRudin.Quartet.Pilot0124.TorsionReduction.no_rational_square_two
#print axioms StrongRudin.Quartet.Pilot0124.TorsionReduction.generator_not_double_chart
