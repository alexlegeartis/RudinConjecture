import StrongRudin.Pilot0124InverseHeightDescent

namespace StrongRudin.Quartet.Pilot0124.InverseHeight

open LocalDescent TorsionReduction

abbrev Terminal := Int × Nat × Nat

def terminals : List Terminal :=
 [(-4,1,4), (-3,1,3), (2,1,8), (6,1,24), (48,1,360), (1,2,15),
  (-50,3,80), (-54,5,144), (-867,13,8211), (-676,17,8372), (294,23,37128)]

private def polynomial (a : Int) (b : Nat) : Int :=
  a*(a+2*(b:Int)*(b:Int))*(a+6*(b:Int)*(b:Int))

private def accepted (a : Int) (b : Nat) : Bool :=
  let p := polynomial a b
  if b=0 ∨ 1018<a.natAbs ∨ Nat.gcd a.natAbs b≠1 ∨ p≤0 then true else
    let c := p.natAbs.sqrt
    if c*c≠p.natAbs then true else
      (a,b,c) ∈ terminals

private theorem square_sqrt (C : Nat) : (C*C).sqrt=C := by
  have l := Nat.sqrt_le (C*C)
  have r := Nat.lt_succ_sqrt (C*C)
  apply Nat.le_antisymm
  · apply Nat.le_of_not_gt
    intro h
    have z := Nat.mul_lt_mul_of_le_of_lt (Nat.le_of_lt h) h (by omega)
    omega
  · apply Nat.le_of_not_gt
    intro h
    have z : (C*C).sqrt.succ≤C := by omega
    have zz := Nat.mul_le_mul z z
    omega

private theorem accepted_sound {a c : Int} {b : Nat}
    (bp : 0<b) (alo : a.natAbs≤1018) (cp : Nat.gcd a.natAbs b=1)
    (nz : c≠0) (curve : c*c=polynomial a b) (h : accepted a b=true) :
    (a,b,c.natAbs) ∈ terminals := by
  have ppos : 0<polynomial a b := by
    rw [← curve]
    rcases Int.lt_or_gt_of_ne nz with neg|pos
    · exact Int.mul_pos_of_neg_of_neg neg neg
    · exact Int.mul_pos pos pos
  have ss : (polynomial a b).natAbs=c.natAbs*c.natAbs := by rw [← curve,Int.natAbs_mul]
  have sq : (polynomial a b).natAbs.sqrt=c.natAbs := by rw [ss,square_sqrt]
  unfold accepted at h
  simpa [Nat.ne_of_gt bp, Nat.not_lt_of_ge alo, cp, Int.not_le_of_gt ppos, sq, ss, square_sqrt] using h

private def coefficients : List Int := [-6,-3,-2,-1,1,2,3,6]

private theorem class_member {a b c : Int} (ok : LocalDescent.admissible a b c=true) :
    a ∈ coefficients := by
  have h : (a,b,c)=(1,1,1) ∨ (a,b,c)=(2,1,2) ∨
      (a,b,c)=(3,2,6) ∨ (a,b,c)=(6,2,3) ∨
      (a,b,c)=(-1,-2,2) ∨ (a,b,c)=(-2,-2,1) ∨
      (a,b,c)=(-3,-1,3) ∨ (a,b,c)=(-6,-1,6) := by
    simpa only [LocalDescent.admissible,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false]
      using ok
  rcases h with h|h|h|h|h|h|h|h <;>
    rw [show a=_ from congrArg Prod.fst h] <;> decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
private theorem table_sound :
    (coefficients.all fun a => (List.range 32).all fun z =>
      (List.range 32).all (fun b => accepted (a*((z:Int)*(z:Int))) b))=true := by
  decide +kernel

theorem integer_terminals {a c d z : Int} {b : Nat}
    (alo : a.natAbs≤1018) (bp : 0<b) (blo : b≤31) (cp : Nat.gcd a.natAbs b=1)
    (nz : c≠0) (dz : d∈coefficients) (zp : 0<z) (factor : a=d*(z*z))
    (curve : c*c=a*(a+2*(b:Int)*(b:Int))*(a+6*(b:Int)*(b:Int))) :
    (a,b,c.natAbs) ∈ terminals := by
  have dpos : 0<d.natAbs := by simp [coefficients] at dz; omega
  have e : z.natAbs*z.natAbs≤a.natAbs := by
    rw [factor,Int.natAbs_mul,Int.natAbs_mul]
    exact Nat.le_mul_of_pos_left _ dpos
  have zb : z.natAbs<32 := by
    by_cases h : z.natAbs<32
    · exact h
    · have bs : 32≤z.natAbs := by omega
      have m : 32*32≤z.natAbs*z.natAbs := Nat.mul_le_mul bs bs
      omega
  have hd := List.all_eq_true.mp table_sound d dz
  have hz := List.all_eq_true.mp hd z.natAbs (List.mem_range.mpr zb)
  have hb := List.all_eq_true.mp hz b (List.mem_range.mpr (by omega))
  rw [Int.natAbs_of_nonneg (Int.le_of_lt zp),← factor] at hb
  exact accepted_sound bp alo cp nz curve hb

theorem rational_terminals {x y : Rat} (on : y^2=E x) (yn : y≠0)
    (hx : H x≤1018) :
    ∃ B : Nat, x.den=B*B ∧ y.den=B^3 ∧ (x.num,B,y.num.natAbs) ∈ terminals := by
  obtain ⟨B,bp,hb,ha,dx,dy,cp,hcurve⟩ := terminal_integer_window on hx
  have nz : y.num≠0 := fun h => yn (Rat.num_eq_zero.mp h)
  obtain ⟨B',_,_,a,b,c,z,_,_,ok,zp,_,_,factor,_,_⟩ := SignedClasses.rational_signed_classes x y on nz
  exact ⟨B,dx,dy,integer_terminals ha bp hb cp nz (class_member ok) zp factor hcurve⟩

end StrongRudin.Quartet.Pilot0124.InverseHeight

#print axioms StrongRudin.Quartet.Pilot0124.InverseHeight.integer_terminals
#print axioms StrongRudin.Quartet.Pilot0124.InverseHeight.rational_terminals