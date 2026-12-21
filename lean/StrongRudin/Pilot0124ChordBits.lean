import StrongRudin.Pilot0124ChordUpper

namespace StrongRudin.Quartet.Pilot0124.ChordCancellation

private theorem power_product_bounds {A B : Nat} (ha : 0<A) (hb : 0<B) :
    2^(A.log2+B.log2) ≤ A*B ∧ A*B<2^(A.log2+B.log2+2) := by
  constructor
  · rw [Nat.pow_add]
    exact Nat.mul_le_mul (Nat.log2_self_le (Nat.ne_of_gt ha)) (Nat.log2_self_le (Nat.ne_of_gt hb))
  · have p : A*B<(2^(A.log2+1))*(2^(B.log2+1)) :=
      Nat.lt_of_le_of_lt
        (Nat.mul_le_mul_right B (Nat.le_of_lt (Nat.lt_log2_self (n:=A))))
        (Nat.mul_lt_mul_of_pos_left (Nat.lt_log2_self (n:=B)) (Nat.two_pow_pos _))
    rw [←Nat.pow_add] at p
    simpa only [Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using p

theorem bit_pair_of_bounds {H A B : Nat} (hp : 0<H) (ap : 0<A) (bp : 0<B)
    (lower : H^2≤256*(A*B)) (upper : A*B≤196*H^2) :
    2*H.log2≤A.log2+B.log2+9 ∧ A.log2+B.log2≤2*H.log2+9 := by
  have hP := power_product_bounds hp hp
  have hO := power_product_bounds ap bp
  have h1 : 2^(2*H.log2) < 2^(A.log2+B.log2+10) := by
    calc
      _ = 2^(H.log2+H.log2) := by congr 1; omega
      _ ≤ H^2 := by simpa only [Nat.pow_two] using hP.1
      _ ≤ 256*(A*B) := lower
      _ < 2^(A.log2+B.log2+10) := by
        have t := Nat.mul_lt_mul_of_pos_left hO.2 (by decide : 0<256)
        have eq : 256*2^(A.log2+B.log2+2)=2^(A.log2+B.log2+10) := by
          rw [show (256:Nat)=2^8 by decide,←Nat.pow_add]; congr 1; omega
        rwa [eq] at t
  have h2 : 2^(A.log2+B.log2) < 2^(2*H.log2+10) := by
    calc
      _ ≤ A*B := hO.1
      _ ≤ 196*H^2 := upper
      _ ≤ 256*H^2 := Nat.mul_le_mul_right _ (by decide)
      _ < 2^(2*H.log2+10) := by
        have t := Nat.mul_lt_mul_of_pos_left hP.2 (by decide : 0<256)
        have eq : 256*2^(H.log2+H.log2+2)=2^(2*H.log2+10) := by
          rw [show (256:Nat)=2^8 by decide,←Nat.pow_add]; congr 1; omega
        rw [eq] at t
        simpa only [Nat.pow_two] using t
  have p := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h1
  have q := (Nat.pow_lt_pow_iff_right (by decide : 1<2)).mp h2
  omega

theorem bit_actual_reduced_pair {X B Y : Int} (prim : X.gcd B=1)
    (curve : Y^2=X*(X+2*B^2)*(X+6*B^2)) (dx : X≠2*B^2) :
    let H := size X (B^2)
    let A := reducedSize (plus X Y B) ((delta X B)^2)
    let C := reducedSize (minus X Y B) ((delta X B)^2)
    2*H.log2≤A.log2+C.log2+9 ∧ A.log2+C.log2≤2*H.log2+9 := by
  dsimp only
  have nz : 0<size X (B^2) := by
    by_cases h : X=0
    · have bn : B≠0 := by intro bz; simp [h,bz] at prim
      exact Nat.lt_of_lt_of_le (by rw [Int.natAbs_pow]; exact Nat.pow_pos (Int.natAbs_pos.mpr bn)) (Nat.le_max_right _ _)
    · exact Nat.lt_of_lt_of_le (Int.natAbs_pos.mpr h) (Nat.le_max_left _ _)
  have low := lower_actual_reduced_pair prim curve dx
  apply bit_pair_of_bounds nz ?_ ?_ low (upper_reduced_pair prim curve dx)
  · by_cases a : reducedSize (plus X Y B) ((delta X B)^2)=0
    · simp [a,Nat.pow_two] at low
      have v := Nat.mul_pos nz nz
      omega
    · omega
  · by_cases a : reducedSize (minus X Y B) ((delta X B)^2)=0
    · simp [a,Nat.pow_two] at low
      have v := Nat.mul_pos nz nz
      omega
    · omega

#print axioms bit_actual_reduced_pair
end StrongRudin.Quartet.Pilot0124.ChordCancellation
