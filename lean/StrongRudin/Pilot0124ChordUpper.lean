import StrongRudin.Pilot0124ChordGcd

namespace StrongRudin.Quartet.Pilot0124.ChordCancellation

private theorem abs_bounds {X B Y : Int}
    (curve : Y^2=X*(X+2*B^2)*(X+6*B^2)) :
    let H := size X (B^2)
    let D := (delta X B)^2
    let T := (twist X B)^2
    D.natAbs≤196*H^2 ∧ T.natAbs≤196*H^2 ∧
    (plus X Y B).natAbs≤196*H^2 ∧ (minus X Y B).natAbs≤196*H^2 := by
  dsimp only
  let H := size X (B^2)
  have x : X.natAbs≤H := Nat.le_max_left _ _
  have b : (B^2).natAbs≤H := Nat.le_max_right _ _
  have sm {a b : Int} {m n : Nat} (ha : a.natAbs≤m) (hb : b.natAbs≤n) :
      (a+b).natAbs≤m+n := Nat.le_trans (Int.natAbs_add_le _ _) (Nat.add_le_add ha hb)
  have sb {a b : Int} {m n : Nat} (ha : a.natAbs≤m) (hb : b.natAbs≤n) :
      (a-b).natAbs≤m+n := Nat.le_trans (Int.natAbs_sub_le _ _) (Nat.add_le_add ha hb)
  have mul {a b : Int} {m n : Nat} (ha : a.natAbs≤m) (hb : b.natAbs≤n) :
      (a*b).natAbs≤m*n := by rw [Int.natAbs_mul]; exact Nat.mul_le_mul ha hb
  have c2 : (2:Int).natAbs≤2 := by decide
  have c6 : (6:Int).natAbs≤6 := by decide
  have c12 : (12:Int).natAbs≤12 := by decide
  have c16 : (16:Int).natAbs≤16 := by decide
  have c24 : (24:Int).natAbs≤24 := by decide
  have c48 : (48:Int).natAbs≤48 := by decide
  have d' : (delta X B).natAbs≤14*H := by
    have h := sb x (mul c2 b)
    unfold delta
    omega
  have t' : (twist X B).natAbs≤14*H := by
    have h := sb (mul c2 x) (mul c12 b)
    unfold twist
    omega
  have x2 : (X+2*B^2).natAbs≤3*H := by have h:=sm x (mul c2 b); omega
  have x6 : (X+6*B^2).natAbs≤7*H := by have h:=sm x (mul c6 b); omega
  have yb2 : ((Y*B)^2).natAbs≤21*H^4 := by
    have he : (Y*B)^2=X*(X+2*B^2)*(X+6*B^2)*B^2 := by
      rw [Int.mul_pow,curve]
    rw [he]
    have hh := mul (mul (mul x x2) x6) b
    have ei : H*(3*H)*(7*H)*H=21*H^4 := by grind
    rwa [ei] at hh
  rw [Int.natAbs_pow] at yb2
  have yb : (Y*B).natAbs≤5*H^2 := by
    apply (Nat.pow_le_pow_iff_left (n:=2) (by decide)).mp
    calc
      (Y*B).natAbs^2 ≤ 21*H^4 := yb2
      _ ≤ 25*H^4 := Nat.mul_le_mul_right _ (by decide)
      _ = (5*H^2)^2 := by rw [Nat.mul_pow,←Nat.pow_mul]
  have dr := Nat.pow_le_pow_left d' 2
  have tr := Nat.pow_le_pow_left t' 2
  have xx : (X^2).natAbs≤H^2 := by rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left x 2
  have bb : (B^4).natAbs≤H^2 := by
    rw [show B^4=(B^2)^2 by rw [←Int.pow_mul],Int.natAbs_pow]
    exact Nat.pow_le_pow_left b 2
  have rr : (raw X B).natAbs≤74*H^2 := by
    unfold raw
    have aa := sm (sm (mul c2 xx) (mul (mul c48 x) b)) (mul c24 bb)
    have eq : 2*H^2+48*H*H+24*H^2=74*H^2 := by grind
    rwa [eq] at aa
  have h16 : (16*Y*B).natAbs≤80*H^2 := by
    rw [Int.mul_assoc]
    simpa only [← Nat.mul_assoc, show 16*5=80 by decide] using mul c16 yb
  change ((delta X B)^2).natAbs≤196*H^2 ∧ ((twist X B)^2).natAbs≤196*H^2 ∧ _
  rw [Int.natAbs_pow,Int.natAbs_pow]
  refine ⟨by simpa [Nat.mul_pow] using dr, by simpa [Nat.mul_pow] using tr, ?_, ?_⟩
  all_goals change _≤196*H^2
  · have h := sm rr h16; unfold plus; omega
  · have h := sb rr h16; unfold minus; omega

theorem upper_reduced_pair {X B Y : Int} (prim : X.gcd B=1)
    (curve : Y^2=X*(X+2*B^2)*(X+6*B^2)) (dx : X≠2*B^2) :
    reducedSize (plus X Y B) ((delta X B)^2) *
        reducedSize (minus X Y B) ((delta X B)^2) ≤ 196*(size X (B^2))^2 := by
  let D := (delta X B)^2
  let T := (twist X B)^2
  let A := plus X Y B
  let C := minus X Y B
  let K := 196*(size X (B^2))^2
  have c := abs_bounds curve
  obtain ⟨hD,hT,hA,hC⟩ : D.natAbs≤K ∧ T.natAbs≤K ∧ A.natAbs≤K ∧ C.natAbs≤K := c
  have ac : A.natAbs*C.natAbs = D.natAbs*T.natAbs := by
    rw [←Int.natAbs_mul,←Int.natAbs_mul,product_numerators X Y B curve]
  have raw : size A D*size C D≤D.natAbs*K := by
    unfold size
    rw [Nat.max_def,Nat.max_def]
    split <;> split
    · exact Nat.mul_le_mul_left _ hD
    · exact Nat.mul_le_mul_left _ hC
    · rw [Nat.mul_comm A.natAbs D.natAbs]; exact Nat.mul_le_mul_left _ hA
    · rw [ac]; exact Nat.mul_le_mul_left _ hT
  rw [reducedSize_exact A D,reducedSize_exact C D] at raw
  have hδ : delta X B≠0 := by unfold delta; omega
  have pos : 0<D.natAbs := by
    change 0<((delta X B)^2).natAbs
    rw [Int.natAbs_pow]
    exact (Nat.pow_pos (n:=2) (Int.natAbs_pos.mpr hδ))
  have hL := Nat.le_of_dvd (by
    have hga : 0<A.gcd D := by
      exact Nat.pos_of_ne_zero (fun h => by have z := (Int.gcd_eq_zero_iff.mp h).2; simp [z] at pos)
    have hgc : 0<C.gcd D := by
      exact Nat.pos_of_ne_zero (fun h => by have z := (Int.gcd_eq_zero_iff.mp h).2; simp [z] at pos)
    exact Nat.mul_pos hga hgc) (joint_cancellation prim curve).1
  have hm := Nat.mul_le_mul_right (reducedSize A D*reducedSize C D) hL
  change reducedSize A D*reducedSize C D≤K
  apply Nat.le_of_mul_le_mul_left _ pos
  refine Nat.le_trans hm ?_
  simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] using raw

#print axioms upper_reduced_pair
end StrongRudin.Quartet.Pilot0124.ChordCancellation
