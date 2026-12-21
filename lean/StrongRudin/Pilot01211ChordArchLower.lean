import StrongRudin.Pilot01211ChordPrimitiveBound

namespace StrongRudin.Quartet.Pilot01211.ChordPrimitiveBound

private theorem abs_le {v C : Int} (lo : -C≤v) (hi : v≤C) :
    (v.natAbs:Int)≤C := by
  by_cases s : 0≤v
  · simpa only [Int.natAbs_of_nonneg s] using hi
  · rw [← Int.natAbs_neg v,Int.natAbs_of_nonneg (show 0≤-v by omega)]
    omega

private theorem raw_abs {a : Int} : -(a.natAbs:Int)≤a ∧ a≤(a.natAbs:Int) := by
  by_cases h : 0≤a
  · rw [Int.natAbs_of_nonneg h]
    omega
  · rw [← Int.natAbs_neg a,Int.natAbs_of_nonneg (show 0≤-a by omega)]
    omega

private theorem abs_square (a : Int) : (a.natAbs:Int)^2=a^2 := by
  by_cases h : 0≤a
  · rw [Int.natAbs_of_nonneg h]
  · rw [← Int.natAbs_neg a,Int.natAbs_of_nonneg (show 0≤-a by omega)]
    grind

theorem chord_raw_lower (a b : Int) :
    (max (a.natAbs:Int) (b.natAbs:Int))^2 ≤ 4*max (leading a b) (constant a b) := by
  let l := linearPlus a b
  let r := linearMinus a b
  let H := max (a.natAbs:Int) (b.natAbs:Int)
  let R := max (l.natAbs:Int) (r.natAbs:Int)
  have lR : (l.natAbs:Int)≤R := Int.le_max_left _ _
  have rR : (r.natAbs:Int)≤R := Int.le_max_right _ _
  have R0 : 0≤R := Int.le_trans (by omega : (0:Int)≤(l.natAbs:Int)) lR
  have Ea : 180*l-2*r=176*a := by unfold l r linearPlus linearMinus; grind
  have Eb : 2*l-r=176*b := by unfold l r linearPlus linearMinus; grind
  have la := @raw_abs l
  have ra := @raw_abs r
  have aR : (a.natAbs:Int)≤2*R := abs_le (by omega) (by omega)
  have bR : (b.natAbs:Int)≤2*R := abs_le (by omega) (by omega)
  have HR : H≤2*R := Int.max_le.mpr ⟨aR,bR⟩
  have H0 : 0≤H := Int.le_trans (by omega : (0:Int)≤(a.natAbs:Int)) (Int.le_max_left _ _)
  have squared := Int.mul_le_mul_of_nonneg_left HR H0
  have squared' := Int.mul_le_mul_of_nonneg_right HR (show 0≤2*R by omega)
  have U := Int.le_trans squared squared'
  have F : H*H=H^2 := by grind
  have G : (2*R)*(2*R)=4*R^2 := by grind
  rw [F,G] at U
  have RM : R^2≤max (leading a b) (constant a b) := by
    change (max (l.natAbs:Int) (r.natAbs:Int))^2 ≤ _
    by_cases o : (l.natAbs:Int)≤(r.natAbs:Int)
    · rw [Int.max_eq_right o,abs_square r]
      exact Int.le_max_right _ _
    · rw [Int.max_eq_left (show (r.natAbs:Int)≤(l.natAbs:Int) by omega),abs_square l]
      exact Int.le_max_left _ _
  exact Int.le_trans U (Int.mul_le_mul_of_nonneg_left RM (by decide))

#print axioms chord_raw_lower
end StrongRudin.Quartet.Pilot01211.ChordPrimitiveBound
