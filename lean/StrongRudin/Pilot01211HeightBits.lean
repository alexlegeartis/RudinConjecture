import StrongRudin.Pilot01211PositiveHeight
import StrongRudin.Pilot0124HeightTelescope

namespace StrongRudin.Quartet.Pilot01211.DuplicateContent

theorem bit_step {x z u v : Int} (hx : 0<x) (hz : 0<z) (prim : u*x+v*z=1) :
    let h := (max x z).toNat.log2
    let h' := (reducedHeight x z).toNat.log2
    4*h ≤ h'+24 ∧ h'≤4*h+18 := by
  let X : Int := max x z
  let Y : Int := reducedHeight x z
  let H := X.toNat
  let W := Y.toNat
  let h := H.log2
  let h' := W.log2
  have Xp : 0<X := by
    have hi : x≤X := Int.le_max_left _ _
    omega
  have eq := reduced_arch_bounds hx hz prim
  change X^4≤15681600*Y ∧ Y≤32400*X^4 at eq
  have Yp : 0<Y := by
    by_cases f : 0<Y
    · exact f
    · have pin := Int.mul_nonpos_of_nonneg_of_nonpos (show (0:Int)≤15681600 by decide) (show Y≤0 by omega)
      have z : 0<X^4 := Int.pow_pos Xp
      have e := eq.1
      omega
  have Hc : (H:Int)=X := Int.toNat_of_nonneg (by omega)
  have Wc : (W:Int)=Y := Int.toNat_of_nonneg (by omega)
  have hn : H≠0 := by omega
  have wn : W≠0 := by omega
  have a : H^4≤(2:Nat)^24*W := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_pow,Int.natCast_mul,Int.natCast_pow,Hc,Wc]
    exact Int.le_trans eq.1 (Int.mul_le_mul_of_nonneg_right (by decide) (by omega))
  have b : W≤32400*H^4 := by
    apply Int.ofNat_le.mp
    rw [Int.natCast_mul,Int.natCast_pow,Wc,Hc]
    exact eq.2
  have loH : 2^h≤H := Nat.log2_self_le hn
  have hiH : H<2^(h+1) := Nat.lt_log2_self
  have hiW : W<2^(h'+1) := Nat.lt_log2_self
  change 4*h≤h'+24 ∧ h'≤4*h+18
  constructor
  · have a' := Nat.pow_le_pow_left loH 4
    rw [←Nat.pow_mul] at a'
    have b' := Nat.mul_lt_mul_of_pos_left hiW (by decide : 0<(2:Nat)^24)
    rw [←Nat.pow_add] at b'
    have lt := Nat.lt_of_le_of_lt (Nat.le_trans a' a) b'
    have lt' : h*4<24+(h'+1) := by
      by_cases hh : h*4<24+(h'+1)
      · exact hh
      · exact False.elim ((Nat.not_le_of_gt lt)
          (Nat.pow_le_pow_right (by decide) (by omega)))
    omega
  · have a' : H^4<(2:Nat)^(4*(h+1)) := by
      have v := Nat.pow_lt_pow_left hiH (by decide : (4:Nat)≠0)
      rw [←Nat.pow_mul] at v
      rwa [Nat.mul_comm (h+1) 4] at v
    have b' : W < (2:Nat)^(4*h+19) := by
      have u := Nat.lt_of_le_of_lt b (Nat.mul_lt_mul_of_pos_left a' (by decide : 0<32400))
      have v := Nat.mul_le_mul_right ((2:Nat)^(4*(h+1))) (by decide : (32400:Nat)≤2^15)
      rw [←Nat.pow_add] at v
      have id : 15+4*(h+1)=4*h+19 := by omega
      rw [id] at v
      exact Nat.lt_of_lt_of_le u v
    have hh := (Nat.log2_lt wn).mpr b'
    omega

theorem normalized_seed32 {h : Nat → Int} (seed : h 5=995)
    (step : ∀ k, 4*h k≤h (k+1)+24 ∧ h (k+1)≤4*h k+18) (n : Nat) :
    (4:Int)^n*2961+24 ≤ 3*h (5+n) ∧ 3*h (5+n)+18≤(4:Int)^n*3003 := by
  let r := fun i => h (5+i)
  have rs (i : Nat) : 4*r i≤r (i+1)+24 ∧ r (i+1)≤4*r i+18 := by
    unfold r
    rw [←Nat.add_assoc]
    exact step (5+i)
  have b := StrongRudin.Quartet.Pilot0124.HeightTelescope.telescope r 24 18 rs n
  dsimp [r] at b
  rw [seed] at b
  omega

#print axioms bit_step
#print axioms normalized_seed32
end StrongRudin.Quartet.Pilot01211.DuplicateContent
