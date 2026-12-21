import StrongRudin.Pilot01211ChordProductContent
import StrongRudin.Pilot01211ChordArchLower

namespace StrongRudin.Quartet.Pilot01211.ChordPrimitiveBound

private theorem endpoints_le {p q r s k : Int} (k0 : 0≤k) :
  max (k*p*r) (k*q*s) ≤ k*(max (p.natAbs:Int) (q.natAbs:Int))*
      (max (r.natAbs:Int) (s.natAbs:Int)) := by
  let P := max (p.natAbs:Int) (q.natAbs:Int)
  let R := max (r.natAbs:Int) (s.natAbs:Int)
  have abs_mul (a b : Int) : a*b≤(a.natAbs:Int)*(b.natAbs:Int) := by
    have h : a*b≤((a*b).natAbs:Int) := by
      by_cases h : 0≤a*b
      · rw [Int.natAbs_of_nonneg h]; exact Int.le_refl _
      · rw [←Int.natAbs_neg (a*b),Int.natAbs_of_nonneg (by omega : 0≤ -(a*b))]
        omega
    simpa only [Int.natAbs_mul,Int.natCast_mul] using h
  have endpoint (a b : Int) (ha : (a.natAbs:Int)≤P) (hb : (b.natAbs:Int)≤R) :
      k*a*b≤k*P*R := by
    have w0 : 0≤(b.natAbs:Int) := by omega
    have a0 := Int.le_trans (by omega : 0≤(a.natAbs:Int)) ha
    have l := Int.mul_le_mul_of_nonneg_right ha w0
    have r := Int.mul_le_mul_of_nonneg_left hb a0
    have m := Int.mul_le_mul_of_nonneg_left (Int.le_trans (abs_mul a b) (Int.le_trans l r)) k0
    simpa only [Int.mul_assoc] using m
  exact Int.max_le.mpr ⟨endpoint _ _ (Int.le_max_left _ _) (Int.le_max_left _ _),
    endpoint _ _ (Int.le_max_right _ _) (Int.le_max_right _ _)⟩

/-- A lower bound on the product of the two rational chord heights
once their primitive factors are identified with the raw quadratic. -/
theorem paired_height_lower {a b k p q r s : Int} (prim : a.gcd b=1)
    (k0 : 0<k) (top : leading a b=k*p*r) (bot : constant a b=k*q*s) :
    (max (a.natAbs:Int) (b.natAbs:Int))^2 ≤
      123904*(max (p.natAbs:Int) (q.natAbs:Int))*(max (r.natAbs:Int) (s.natAbs:Int)) := by
  have K := Int.le_of_dvd (by decide : (0:Int)<30976) (fixed_chord_factor_scale prim top bot)
  have H := chord_raw_lower a b
  rw [top,bot] at H
  have E := endpoints_le (p:=p) (q:=q) (r:=r) (s:=s) (Int.le_of_lt k0)
  have L := Int.mul_le_mul_of_nonneg_left E (by decide : (0:Int)≤4)
  have L1 := Int.mul_le_mul_of_nonneg_right K
    (show 0≤max (p.natAbs:Int) (q.natAbs:Int) by omega)
  have L2 := Int.mul_le_mul_of_nonneg_right L1
    (show 0≤max (r.natAbs:Int) (s.natAbs:Int) by omega)
  have L3 := Int.mul_le_mul_of_nonneg_left L2 (by decide : (0:Int)≤4)
  rw [show 4*(30976*(max (p.natAbs:Int) (q.natAbs:Int))*(max (r.natAbs:Int) (s.natAbs:Int)))=
      123904*(max (p.natAbs:Int) (q.natAbs:Int))*(max (r.natAbs:Int) (s.natAbs:Int))
      by grind] at L3
  exact Int.le_trans H (Int.le_trans L L3)

#print axioms paired_height_lower
end StrongRudin.Quartet.Pilot01211.ChordPrimitiveBound
