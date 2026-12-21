import StrongRudin.Pilot01211Height64
namespace StrongRudin.Quartet.Pilot0124.Height64
open HeightCap HeightTelescope
def seed64 : Int × Int := orbit (2,1) 6
def obits (P : Int × Int) (n : Nat) : Int := bitFloor (orbit P n)

set_option maxRecDepth 100000 in
theorem seed_height : bitFloor seed64=3992 := by decide +kernel

theorem seed_primitive : Int.gcd seed64.1 seed64.2=1 := by
  exact orbit_primitive (P:=(2,1)) (by decide) 6

theorem odd_caps_of_exact_doubling {P : Int × Int} {m : Nat} (pr : Int.gcd P.1 P.2=1)
    (odd : m%2=1)
    (bounded : ∃ C : Int, ∀ n, (m:Int)^2*(3*obits seed64 n) ≤ 4096*(3*obits P n)+C) :
    (obits P 0≤4600 → m≤67) ∧ (obits P 0≤4274 → m≤65) := by
  obtain ⟨C,rel⟩ := bounded
  have sa : obits seed64 0=3992 := by
    change (bitFloor seed64:Int)=3992
    rw [seed_height]
    decide
  have ha (n : Nat) : (4:Int)^n*11922+24 ≤ 3*obits seed64 n := by
    have t := (telescope (obits seed64) 22 11 (orbit_step seed_primitive) n).1
    rw [sa,show (3:Int)*3992-22=11954 by decide] at t
    have e : (4:Int)^n * 2 ≥ 2 := by
      have p : (0:Int)<4^n := Int.pow_pos (by decide)
      omega
    have d' : (4:Int)^n*11922+2≤(4:Int)^n*11954 := by
      have i : (4:Int)^n*11954 = (4:Int)^n*11922+(4:Int)^n*32 := by grind
      omega
    omega
  have hb (n : Nat) : 3*obits P n ≤ (4:Int)^n*(3*obits P 0+24) := by
    have t := (telescope (obits P) 22 11 (orbit_step pr) n).2
    have h := Int.mul_le_mul_of_nonneg_left (show 3*obits P 0+11≤3*obits P 0+24 by omega)
      (show (0:Int)≤4^n from Int.pow_nonneg (by decide))
    omega
  have cap := Pilot01211.Height64.caps_from_64_lower m (obits P 0)
    (Pilot01211.Height64.heightLawsOfUniformError ha hb rel)
  exact ⟨fun z => by have := cap.1 z; omega,fun z => by have := cap.2 z; omega⟩

#print axioms seed_height
#print axioms seed_primitive
#print axioms odd_caps_of_exact_doubling
end StrongRudin.Quartet.Pilot0124.Height64
