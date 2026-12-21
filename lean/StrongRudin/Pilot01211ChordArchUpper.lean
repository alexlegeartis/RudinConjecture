import StrongRudin.Pilot01211ChordPairedHeight

namespace StrongRudin.Quartet.Pilot01211.ChordPrimitiveBound

def size (a b : Int) : Nat := max a.natAbs b.natAbs

theorem product_factors_le (p q r s : Int) :
    size p q * size r s ≤ 2*(max (max (p*r).natAbs (p*s+q*r).natAbs) (q*s).natAbs) := by
  let M := max (max (p*r).natAbs (p*s+q*r).natAbs) (q*s).natAbs
  have hm0 : (p*r).natAbs ≤ M := Nat.le_trans (Nat.le_max_left ..) (Nat.le_max_left ..)
  have hm1 : (p*s+q*r).natAbs ≤ M := Nat.le_trans (Nat.le_max_right ..) (Nat.le_max_left ..)
  have hm2 : (q*s).natAbs ≤ M := Nat.le_max_right ..
  have c₁ := Int.natAbs_sub_le (p*s+q*r) (q*r)
  have c₂ := Int.natAbs_sub_le (p*s+q*r) (p*s)
  rw [show p*s+q*r-q*r=p*s by omega] at c₁
  rw [show p*s+q*r-p*s=q*r by omega] at c₂
  unfold size
  rcases Nat.le_total q.natAbs p.natAbs with h|h <;>
    rcases Nat.le_total s.natAbs r.natAbs with k|k
  · rw [Nat.max_eq_left h,Nat.max_eq_left k,←Int.natAbs_mul]; omega
  · rw [Nat.max_eq_left h,Nat.max_eq_right k,←Int.natAbs_mul]
    have H : (q*r).natAbs ≤ (q*s).natAbs := by simp only [Int.natAbs_mul]; exact Nat.mul_le_mul_left _ k
    omega
  · rw [Nat.max_eq_right h,Nat.max_eq_left k,←Int.natAbs_mul]
    have H : (p*s).natAbs ≤ (q*s).natAbs := by simp only [Int.natAbs_mul]; exact Nat.mul_le_mul_right _ h
    omega
  · rw [Nat.max_eq_right h,Nat.max_eq_right k,←Int.natAbs_mul]; omega

theorem chord_raw_upper (a b : Int) :
    max (max (leading a b).natAbs (middle a b).natAbs) (constant a b).natAbs ≤ 33124 * (size a b)^2 := by
  let H := size a b
  have ha : a.natAbs ≤ H := Nat.le_max_left ..
  have hb : b.natAbs ≤ H := Nat.le_max_right ..
  have hmul {u v A B : Nat} (h : u≤A*H) (k : v≤B*H) :
      u*v≤(A*B)*H^2 := by
    simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm,Nat.pow_two] using Nat.mul_le_mul h k
  have ha1 : (a-2*b).natAbs≤3*H := by
    have z := Int.natAbs_sub_le a (2*b)
    simp only [Int.natAbs_mul] at z
    omega
  have ha2 : (2*(a-90*b)).natAbs≤182*H := by
    have z := Int.natAbs_sub_le a (90*b)
    simp only [Int.natAbs_mul] at z ⊢
    have h2 : (2:Int).natAbs=2 := rfl
    have h90 : (90:Int).natAbs=90 := rfl
    rw [h90] at z
    rw [h2]
    omega
  have hm1 : (2*a+180*b).natAbs≤182*H := by
    have z := Int.natAbs_add_le (2*a) (180*b)
    simp only [Int.natAbs_mul] at z
    omega
  have hm2 : (a+2*b).natAbs≤3*H := by
    have z := Int.natAbs_add_le a (2*b)
    simp only [Int.natAbs_mul] at z
    omega
  have hm3 : (116*a).natAbs≤116*H := by
    rw [Int.natAbs_mul,show (116:Int).natAbs=116 from rfl]
    omega
  have hb1 : b.natAbs≤1*H := by omega
  have M := Int.natAbs_add_le ((2*a+180*b)*(a+2*b)) (116*a*b)
  simp only [Int.natAbs_mul] at M
  have U := hmul hm1 hm2
  have V := hmul hm3 hb1
  simp only [Int.natAbs_mul] at V
  have A := hmul ha1 ha1
  have C := hmul ha2 ha2
  change max (max (leading a b).natAbs (middle a b).natAbs) (constant a b).natAbs≤33124*H^2
  unfold leading middle constant linearPlus linearMinus
  simp only [Int.natAbs_pow,Int.natAbs_mul]
  simp only [Int.natAbs_mul] at C
  simp only [Nat.pow_two] at A C U V ⊢
  have h2 : (2:Int).natAbs=2 := rfl
  have hn2 : (-2:Int).natAbs=2 := rfl
  rw [h2,hn2]
  rw [h2] at C
  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨by omega,by omega⟩,by omega⟩

end StrongRudin.Quartet.Pilot01211.ChordPrimitiveBound
