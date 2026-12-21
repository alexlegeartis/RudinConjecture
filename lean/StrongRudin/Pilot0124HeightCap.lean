import Lean

namespace StrongRudin.Quartet.Pilot0124.HeightCap

def reduce (a : Int × Int) : Int × Int :=
  let g : Int := Int.gcd a.1 a.2
  (a.1/g,a.2/g)

def double (a : Int × Int) : Int × Int :=
  reduce ((a.1*a.1-12*a.2*a.2)^2,
    4*a.1*a.2*(a.1+2*a.2)*(a.1+6*a.2))

def bitFloor (a : Int × Int) : Nat :=
  (max a.1.natAbs a.2.natAbs).log2

theorem height_floor_eight : bitFloor (double (double (double (2,1))))=60 := by
  decide +kernel

def bits (n : Nat) := n.log2+1

theorem constants :
    4*(2+bits 2+bits 6+bits (6-2))+bits 6+2=45 ∧
    4*bits (6+1)+4=16 ∧ (3*8100+16)*64=1556224 := by decide +kernel

/-- Exact numerical consequence of the common height inequality,
with the floor at the known eighth doubling and the 8100-bit cap.
The real curve height inequality remains an explicit hypothesis. -/
theorem multiplier_le_107 (m : Nat) (mh : Int) (top : mh≤8100) (odd : m%2=1)
    (law : (m:Int)^2*(3*60-45)≤64*(3*mh+16)) :
    m≤107 := by
  by_cases h : m≤107
  · exact h
  · have u : (109:Int)≤m := by omega
    have p : 0≤(m:Int) := by omega
    have l := Int.mul_le_mul_of_nonneg_right u (by decide : (0:Int)≤109)
    have r := Int.mul_le_mul_of_nonneg_left u p
    rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul] at law
    omega

end StrongRudin.Quartet.Pilot0124.HeightCap

#print axioms StrongRudin.Quartet.Pilot0124.HeightCap.height_floor_eight
#print axioms StrongRudin.Quartet.Pilot0124.HeightCap.constants
#print axioms StrongRudin.Quartet.Pilot0124.HeightCap.multiplier_le_107
