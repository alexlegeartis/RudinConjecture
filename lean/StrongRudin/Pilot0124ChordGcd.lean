import StrongRudin.Pilot0124ChordCancellation

namespace StrongRudin.Quartet.Pilot0124.ChordCancellation

theorem gcd_delta_twist_dvd {X B : Int} (prim : X.gcd B=1) :
    (delta X B).gcd (twist X B) ∣ 8 := by
  have gB : (delta X B).gcd B=1 := by
    unfold delta
    have e : X-2*B^2=X-(2*B)*B := by grind
    rw [e,Int.gcd_sub_mul_right_left,prim]
  have gB2 : (delta X B).gcd (B^2)=1 :=
    Int.gcd_pow_right_of_gcd_eq_one gB
  have eq0 : twist X B = -8*B^2+2*delta X B := by unfold twist delta; grind
  rw [eq0,Int.gcd_add_mul_right_right,
    Int.gcd_mul_left_right_of_gcd_eq_one gB2]
  exact Int.gcd_dvd_natAbs_right _ _

/-- Both secants together cancel between one and sixty-four copies
of the squared horizontal difference. -/
theorem joint_cancellation {X Y B : Int} (prim : X.gcd B=1)
    (curve : Y^2=X*(X+2*B^2)*(X+6*B^2)) :
    ((delta X B)^2).natAbs ∣
      (plus X Y B).gcd ((delta X B)^2)*(minus X Y B).gcd ((delta X B)^2) ∧
    (plus X Y B).gcd ((delta X B)^2)*(minus X Y B).gcd ((delta X B)^2)
      ∣ ((delta X B)^2).natAbs*64 := by
  let D := (delta X B)^2
  let T := (twist X B)^2
  let A := plus X Y B
  let C := minus X Y B
  have id : A*C=D*T := product_numerators X Y B curve
  change D.natAbs ∣ A.gcd D * C.gcd D ∧ A.gcd D * C.gcd D ∣ D.natAbs*64
  constructor
  · have dd : D ∣ A*C := ⟨T,id⟩
    have hh := Int.dvd_gcd_mul_gcd_iff_dvd_mul.mpr dd
    have hn := Int.natAbs_dvd_natAbs.mpr hh
    simpa only [Int.natAbs_mul,Int.natAbs_natCast,Int.gcd_comm] using hn
  · have h1 : A.gcd D*C.gcd D ∣ (A*C).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.mul_dvd_mul (Int.gcd_dvd_natAbs_left A D) (Int.gcd_dvd_natAbs_left C D)
    have h2 : A.gcd D*C.gcd D ∣ (D*D).natAbs := by
      rw [Int.natAbs_mul]
      exact Nat.mul_dvd_mul (Int.gcd_dvd_natAbs_right A D) (Int.gcd_dvd_natAbs_right C D)
    have h := Nat.dvd_gcd h2 (id ▸ h1)
    rw [← Int.gcd_eq_natAbs_gcd_natAbs,Int.gcd_mul_left] at h
    have gg : D.gcd T ∣ 64 := by
      change Int.gcd ((delta X B)^2) ((twist X B)^2) ∣ 64
      rw [Int.pow_gcd_pow]
      simpa only [Nat.pow_two] using Nat.mul_dvd_mul (gcd_delta_twist_dvd prim) (gcd_delta_twist_dvd prim)
    exact Nat.dvd_trans h (Nat.mul_dvd_mul_left D.natAbs gg)

#print axioms joint_cancellation
end StrongRudin.Quartet.Pilot0124.ChordCancellation

namespace StrongRudin.Quartet.Pilot0124.ChordCancellation

def size (a b : Int) : Nat := max a.natAbs b.natAbs

theorem input_size {X B : Int} :
    (size X (B^2))^2 ≤ 4*max ((delta X B)^2).natAbs ((twist X B)^2).natAbs := by
  let U := max (delta X B).natAbs (twist X B).natAbs
  have h1 : (6*delta X B-twist X B).natAbs ≤ 6*U+U := by
    apply Nat.le_trans (Int.natAbs_sub_le _ _)
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left 6 (Nat.le_max_left _ _)) (Nat.le_max_right _ _)
  have h2 : (2*delta X B-twist X B).natAbs ≤ 2*U+U := by
    apply Nat.le_trans (Int.natAbs_sub_le _ _)
    rw [Int.natAbs_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 (Nat.le_max_left _ _)) (Nat.le_max_right _ _)
  have i1 : 6*delta X B-twist X B=4*X := by unfold delta twist; grind
  have i2 : 2*delta X B-twist X B=8*B^2 := by unfold delta twist; grind
  rw [i1,Int.natAbs_mul] at h1
  rw [i2,Int.natAbs_mul] at h2
  change 4*X.natAbs≤6*U+U at h1
  change 8*(B^2).natAbs≤2*U+U at h2
  have cap : size X (B^2)≤2*U := Nat.max_le.mpr ⟨by omega, by omega⟩
  have fin := Nat.pow_le_pow_left cap 2
  have hm : U^2 = max ((delta X B)^2).natAbs ((twist X B)^2).natAbs := by
    unfold U
    simp only [Int.natAbs_pow]
    rw [Nat.max_def]
    split
    · symm; exact Nat.max_eq_right (Nat.pow_le_pow_left (by omega) 2)
    · symm; exact Nat.max_eq_left (Nat.pow_le_pow_left (by omega) 2)
  rwa [Nat.mul_pow,hm] at fin

theorem raw_pair_lower {X Y B : Int} (curve : Y^2=X*(X+2*B^2)*(X+6*B^2)) :
    ((delta X B)^2).natAbs * (size X (B^2))^2 ≤
      4*(size (plus X Y B) ((delta X B)^2) *
       size (minus X Y B) ((delta X B)^2)) := by
  let D := (delta X B)^2
  let T := (twist X B)^2
  let A := plus X Y B
  let C := minus X Y B
  have h1 : D.natAbs * D.natAbs ≤ size A D * size C D :=
    Nat.mul_le_mul (Nat.le_max_right _ _) (Nat.le_max_right _ _)
  have h2 : D.natAbs * T.natAbs ≤ size A D * size C D := by
    rw [← Int.natAbs_mul, ← product_numerators X Y B curve, Int.natAbs_mul]
    exact Nat.mul_le_mul (Nat.le_max_left _ _) (Nat.le_max_left _ _)
  have h3 : D.natAbs * max D.natAbs T.natAbs ≤ size A D * size C D := by
    rw [Nat.max_def]
    split
    · exact h2
    · exact h1
  change D.natAbs * (size X (B^2))^2 ≤ 4*(size A D*size C D)
  exact Nat.le_trans
    (Nat.mul_le_mul_left _ (input_size (X:=X) (B:=B)))
    (by rw [←Nat.mul_assoc,Nat.mul_comm D.natAbs 4,Nat.mul_assoc]; exact Nat.mul_le_mul_left 4 h3)

theorem reduced_pair_lower {X Y B : Int} {HP HM : Nat}
    (prim : (X:Int).gcd B=1)
    (curve : (Y:Int)^2=(X:Int)*((X:Int)+2*(B:Int)^2)*((X:Int)+6*(B:Int)^2))
    (dx : (X:Int)≠2*(B:Int)^2)
    (pReduced :
      size (plus X Y B) ((delta X B)^2) =
        (plus X Y B).gcd ((delta X B)^2)*HP)
    (mReduced :
      size (minus X Y B) ((delta X B)^2) =
        (minus X Y B).gcd ((delta X B)^2)*HM) :
    (size X ((B:Int)^2))^2 ≤ 256*(HP*HM) := by
  let D := (delta X B)^2
  have dn : delta X B ≠ 0 := by unfold delta; omega
  have positive : 0<D.natAbs := by simpa [D,Int.natAbs_pow] using
    (Nat.pow_pos (n:=2) (Int.natAbs_pos.mpr dn))
  have h := raw_pair_lower curve
  rw [pReduced,mReduced] at h
  have g := Nat.le_of_dvd (by omega : 0<D.natAbs*64) (joint_cancellation prim curve).2
  have k := Nat.mul_le_mul_right (HP*HM) g
  have hk := Nat.mul_le_mul_left 4 k
  have a := Nat.le_trans h
    (by simpa only [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hk)
  change D.natAbs*(size X (B^2))^2 ≤ HP*(HM*(4*(64*D.natAbs))) at a
  have identity : HP*(HM*(4*(64*D.natAbs)))=D.natAbs*(256*(HP*HM)) := by grind
  rw [identity] at a
  exact Nat.le_of_mul_le_mul_left a positive

#print axioms reduced_pair_lower
end StrongRudin.Quartet.Pilot0124.ChordCancellation

namespace StrongRudin.Quartet.Pilot0124.ChordCancellation

def reducedSize (a d : Int) : Nat := size (a/(a.gcd d:Int)) (d/(a.gcd d:Int))

theorem reducedSize_exact (a d : Int) : size a d = a.gcd d * reducedSize a d := by
  have ha := Int.ediv_mul_cancel (Int.gcd_dvd_left a d)
  have hd := Int.ediv_mul_cancel (Int.gcd_dvd_right a d)
  have hA := congrArg Int.natAbs ha
  have hD := congrArg Int.natAbs hd
  rw [Int.natAbs_mul,Int.natAbs_natCast] at hA hD
  unfold size reducedSize
  rw [←hA,←hD]
  rw [Nat.mul_comm _ (a.gcd d), Nat.mul_comm _ (a.gcd d)]
  unfold size
  by_cases h : (a/(a.gcd d:Int)).natAbs≤(d/(a.gcd d:Int)).natAbs
  · rw [Nat.max_eq_right h,Nat.max_eq_right (Nat.mul_le_mul_left _ h)]
  · have hh : (d/(a.gcd d:Int)).natAbs≤(a/(a.gcd d:Int)).natAbs := by omega
    rw [Nat.max_eq_left hh,Nat.max_eq_left (Nat.mul_le_mul_left _ hh)]

theorem lower_actual_reduced_pair {X Y B : Int}
    (prim : X.gcd B=1)
    (curve : Y^2 = X*(X+2*B^2)*(X+6*B^2)) (dx : X≠2*B^2) :
    (size X (B^2))^2 ≤ 256 *
      (reducedSize (plus X Y B) ((delta X B)^2) *
       reducedSize (minus X Y B) ((delta X B)^2)) :=
  reduced_pair_lower prim curve dx (reducedSize_exact _ _) (reducedSize_exact _ _)

#print axioms lower_actual_reduced_pair
end StrongRudin.Quartet.Pilot0124.ChordCancellation
