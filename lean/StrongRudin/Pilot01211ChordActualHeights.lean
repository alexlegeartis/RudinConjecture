import StrongRudin.Pilot01211ChordArchUpper
import StrongRudin.Pilot01211RecurrenceCoordinates

namespace StrongRudin.Quartet.Pilot01211.ChordPrimitiveBound
open StrongRudin.Quartet.Pilot01211.RecurrenceCoordinates

private theorem raw_eval (a b : Int) (x t : Rat) (h : x*b=a) :
    (b:Rat)^2*poly x 2 t =
    (leading a b:Rat)*t^2+(middle a b:Rat)*t+(constant a b:Rat) := by
  unfold poly leading middle constant linearPlus linearMinus
  simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_pow]
  push_cast
  grind

theorem actual_chord_heights {a b p q r s u v w j : Int} {x y lp lm xp xm : Rat}
    (primitive : a.gcd b=1) (den : b≠0) (x2 : x≠2) (xval : x*b=a)
    (curve : y^2=cubic x)
    (plus : lp*(x-2)=y-22) (minus : lm*(x-2)=y+22)
    (plusX : xp=lp^2-31-x) (minusX : xm=lm^2-31-x)
    (p0 : 0<p) (r0 : 0<r)
    (pval : (p:Rat)*xp= -(q:Rat)) (rval : (r:Rat)*xm= -(s:Rat))
    (pp : u*p+v*q=1) (rr : w*r+j*s=1) :
    (max (a.natAbs:Int) (b.natAbs:Int))^2 ≤
       123904*(max (p.natAbs:Int) (q.natAbs:Int))*(max (r.natAbs:Int) (s.natAbs:Int)) ∧
    size p q * size r s ≤ 66248 * (size a b)^2 := by
  have f (t : Rat) : poly x 2 t = (x-2)^2*(t-xm)*(t-xp) := by
    apply chord_factor x y 2 22 lp lm xp xm t x2 curve (by decide +kernel) plus minus
    · rw [plusX]; grind
    · rw [minusX]; grind
  let k : Rat := (leading a b:Rat)/((p:Rat)*r)
  have pn : (p:Rat)≠0 := by exact_mod_cast Int.ne_of_gt p0
  have rn : (r:Rat)≠0 := by exact_mod_cast Int.ne_of_gt r0
  have kEq : k*((p:Rat)*r)=(leading a b:Rat) :=
    Rat.div_mul_cancel (fun h => (Rat.mul_eq_zero.mp h).elim pn rn)
  have eq (t : Rat) :
      (leading a b:Rat)*t^2+(middle a b:Rat)*t+(constant a b:Rat) =
      k*((p:Rat)*t+q)*((r:Rat)*t+s) := by
    rw [←raw_eval a b x t xval,f]
    have hL : (leading a b:Rat)=(b:Rat)^2*(x-2)^2 := by
      unfold leading linearPlus
      simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_pow]
      push_cast
      grind
    have eP : (p:Rat)*(t-xp)=(p:Rat)*t+q := by grind
    have eR : (r:Rat)*(t-xm)=(r:Rat)*t+s := by grind
    calc
      _ = (leading a b:Rat)*((t-xm)*(t-xp)) := by rw [hL]; grind
      _ = k*((p:Rat)*(t-xp))*((r:Rat)*(t-xm)) := by rw [←kEq]; grind
      _ = _ := by rw [eP,eR]
  have ac : (leading a b:Rat)=k*(p*r:Int) := by
    rw [Rat.intCast_mul]
    exact kEq.symm
  have bc : (middle a b:Rat)=k*(p*s+q*r:Int) := by
    have p1 := eq 1
    have pm := eq (-1)
    simp only [Rat.intCast_add,Rat.intCast_mul]
    grind
  have cc : (constant a b:Rat)=k*(q*s:Int) := by
    have e := eq 0
    simp only [Rat.intCast_mul]
    grind
  obtain ⟨K,HK⟩ := integral_scalar_of_primitive_factors pp rr ac bc cc
  rw [HK,←Rat.intCast_mul] at ac bc cc
  have it := Rat.intCast_inj.mp ac
  have ib := Rat.intCast_inj.mp bc
  have ic := Rat.intCast_inj.mp cc
  have L : 0<leading a b := by
    have t : a-2*b≠0 := by
      intro e
      have E := congrArg (fun z : Int => (z:Rat)) e
      simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_zero] at E
      have bn : (b:Rat)≠0 := by exact_mod_cast den
      have T : (x-2)*(b:Rat)=0 := by push_cast at E; grind
      exact (Rat.mul_eq_zero.mp T).elim (by intro t; apply x2; grind) bn
    unfold leading linearPlus
    by_cases P : 0<a-2*b
    · exact Int.pow_pos P
    · rw [show (a-2*b)^2=(2*b-a)^2 by grind]
      exact Int.pow_pos (by omega)
  have K0 : 0<K := by
    by_cases z : 0<K
    · exact z
    · have u := Int.mul_nonpos_of_nonpos_of_nonneg (show K≤0 by omega)
          (Int.mul_nonneg (by omega : 0≤p) (by omega : 0≤r))
      rw [←it] at u
      omega
  refine ⟨paired_height_lower primitive K0 (by simpa only [Int.mul_assoc] using it)
    (by simpa only [Int.mul_assoc] using ic),?_⟩
  have k1 : 1 ≤ K.natAbs := by omega
  have scale (z : Int) : z.natAbs ≤ (K*z).natAbs := by
    rw [Int.natAbs_mul]
    simpa using Nat.mul_le_mul_right z.natAbs k1
  have a₀ : (p*r).natAbs ≤ (leading a b).natAbs := by rw [it]; exact scale _
  have a₁ : (p*s+q*r).natAbs ≤ (middle a b).natAbs := by rw [ib]; exact scale _
  have a₂ : (q*s).natAbs ≤ (constant a b).natAbs := by rw [ic]; exact scale _
  have maxMono {u v U V : Nat} (e : u≤U) (f : v≤V) : max u v ≤ max U V :=
    Nat.max_le.mpr ⟨Nat.le_trans e (Nat.le_max_left ..),Nat.le_trans f (Nat.le_max_right ..)⟩
  have bound := Nat.le_trans (maxMono (maxMono a₀ a₁) a₂) (chord_raw_upper a b)
  have cert := Nat.mul_le_mul_left 2 bound
  exact Nat.le_trans (product_factors_le p q r s) (by simpa [←Nat.mul_assoc] using cert)

#print axioms actual_chord_heights
end StrongRudin.Quartet.Pilot01211.ChordPrimitiveBound
