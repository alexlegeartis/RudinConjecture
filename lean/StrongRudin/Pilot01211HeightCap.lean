import Std
namespace StrongRudin.Quartet.Pilot01211.HeightCap
theorem cap_from_heightLaw_int (f : Nat → Int) (m : Nat)
    (h : (m:Int)^2 * (3*f (2^5)-67) ≤ 4^5*(3*f m+24))
    (hm : f m ≤ 4600) (h32 : f 32 = 995) : m ≤ 69 := by
  change (m:Int)^2 * (3*f 32-67) ≤ 1024*(3*f m+24) at h
  rw [h32] at h
  by_cases H : m ≤ 69
  · exact H
  have k : (70:Int) ≤ m := by omega
  have kp : 0 ≤ (m:Int) := by omega
  have h₁ : (70:Int)*70 ≤ (m:Int)*70 := Int.mul_le_mul_of_nonneg_right k (by decide)
  have h₂ : (m:Int)*70 ≤ (m:Int)*(m:Int) := Int.mul_le_mul_of_nonneg_left k kp
  rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul] at h
  omega

theorem cap4274_from_heightLaw_int (f : Nat → Int) (m : Nat)
    (h : (m:Int)^2 * (3*f (2^5)-67) ≤ 4^5*(3*f m+24))
    (hm : f m ≤ 4274) (h32 : f 32 = 995) : m ≤ 67 := by
  change (m:Int)^2 * (3*f 32-67) ≤ 1024*(3*f m+24) at h
  rw [h32] at h
  by_cases H : m ≤ 67
  · exact H
  have k : (68:Int) ≤ m := by omega
  have kp : 0 ≤ (m:Int) := by omega
  have h₁ : (68:Int)*68 ≤ (m:Int)*68 := Int.mul_le_mul_of_nonneg_right k (by decide)
  have h₂ : (m:Int)*68 ≤ (m:Int)*(m:Int) := Int.mul_le_mul_of_nonneg_left k kp
  rw [Int.pow_succ,Int.pow_succ,Int.pow_zero,Int.one_mul] at h
  omega
def bits (n : Nat) := n.log2 + 1
theorem pilot_constants :
    4*bits (20+1)+4=24 ∧
    4*(2+bits 9+bits 20+bits (20-9))+bits 20+2=67 ∧
    3*(995:Int)-67=2918 ∧ 3*4600+24=13824 ∧ 3*4274+24=12846 := by
  decide +kernel
#print axioms pilot_constants
#print axioms cap_from_heightLaw_int
#print axioms cap4274_from_heightLaw_int
end StrongRudin.Quartet.Pilot01211.HeightCap
