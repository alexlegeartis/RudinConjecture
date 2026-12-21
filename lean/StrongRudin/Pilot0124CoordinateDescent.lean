import StrongRudin.Pilot0124TorsionReduction

/-! Coordinates for one representative descent step at 0124.
Every class is covered, including the +T and -T exceptions. -/
namespace StrongRudin.Quartet.Pilot0124.TorsionReduction

open LocalDescent

def DoubleChart (X Y : Rat) : Prop :=
  ∃ qx qy m : Rat, qy≠0 ∧ qy^2=E qx ∧ (2*qy)*m=3*qx^2+16*qx+12 ∧
    X=m^2-8-2*qx ∧ Y=m*(qx-X)-qy

def MinusTChart (X Y R S : Rat) : Prop :=
  ∃ m : Rat, X≠2 ∧ m*(X-2)=Y+8 ∧
    R=m^2-10-X ∧ S=m*(2-R)+8

/-- The subtracted point is on the same curve, not merely two
numbers satisfying a tangent-coordinate expression. -/
theorem MinusTChart.onCurve {X Y R S : Rat} (h : MinusTChart X Y R S)
    (on : Y^2=E X) : S^2=E R := by
  obtain ⟨m,neq,line,coord,ord⟩ := h
  have cubic := secant_polynomial X Y m neq on line R
  change E R-(m*R+(-8-2*m))^2=(R-X)*(R-2)*(R-(m^2-10-X)) at cubic
  rw [← coord] at cubic
  have lineR : m*R+(-8-2*m)= -S := by rw [ord]; grind
  rw [lineR] at cubic
  grind

def RelativeDoubleChart (X Y : Rat) : Prop :=
  (X=2 ∧ (Y=8 ∨ Y= -8)) ∨ DoubleChart X Y ∨
    ∃ R S, MinusTChart X Y R S ∧ DoubleChart R S

/-- The sign of a rational square root is chosen to realize the
actual y-coordinate, not just its square. -/
theorem half_unit_class {X Y r s t : Rat} (curve : Y^2=E X)
    (xr : X=r^2) (xs : X+2=s^2) (xt : X+6=t^2) : DoubleChart X Y := by
  have e : (Y+r*s*t)*(Y-r*s*t)=0 := by
    calc
      _=Y^2-(r^2*s^2*t^2) := by grind
      _=0 := by rw [curve,← xr,← xs,← xt]; unfold E; grind
  have finish (a : Rat) (ha : a^2=X) (ya : -(a*s*t)=Y) : DoubleChart X Y := by
    let qx := a^2+(a*s+a*t+s*t)
    let qy := -((a+s)*(a+t)*(s+t))
    let m := -(a+s+t)
    have H := explicit_half a s t (by rw [ha]; exact xs.symm) (by rw [ha]; exact xt.symm)
    change qy≠0 ∧ qy^2=E qx ∧ (2*qy)*m=3*qx^2+16*qx+12 ∧
      a^2=m^2-8-2*qx ∧ -(a*s*t)=m*(qx-a^2)-qy at H
    rw [ha,ya] at H
    exact ⟨qx,qy,m,H⟩
  rcases Rat.mul_eq_zero.mp e with w|w
  · exact finish r xr.symm (by grind)
  · exact finish (-r) (by grind) (by grind)

/-- All branches of the reduced class are constructive: a double,
T+double, or the two actual point coordinates ±T. -/
theorem half_reduced {X Y : Rat} (curve : Y^2=E X)
    (cls : IsUnitOrT X) : RelativeDoubleChart X Y := by
  obtain ⟨r,s,t,rn,sn,tn,unit|nearT⟩ := cls
  · exact Or.inr (Or.inl (half_unit_class curve unit.1 unit.2.1 unit.2.2))
  · by_cases base : X=2
    · left
      refine ⟨base,?_⟩
      have e : (Y-8)*(Y+8)=0 := by
        change Y^2=X*(X+2)*(X+6) at curve
        rw [base] at curve
        grind
      exact (Rat.mul_eq_zero.mp e).imp (by grind) (by grind)
    · right
      right
      let p : Rat := s/2
      let q : Rat := t/2
      have pn : p≠0 := by
        intro h
        have pp : p*2=s := Rat.div_mul_cancel (by decide)
        rw [h,Rat.zero_mul] at pp
        exact sn pp.symm
      have qn : q≠0 := by
        intro h
        have qq : q*2=t := Rat.div_mul_cancel (by decide)
        rw [h,Rat.zero_mul] at qq
        exact tn qq.symm
      have pp : p*2=s := Rat.div_mul_cancel (by decide)
      have qq : q*2=t := Rat.div_mul_cancel (by decide)
      have h₁ : X+2=4*p^2 := by rw [nearT.2.1,← pp]; grind
      have h₂ : X+6=8*q^2 := by rw [nearT.2.2,← qq]; grind
      let m := (Y+8)/(X-2)
      let R := m^2-10-X
      let S := -(m*(R-2)-8)
      have half := signed_quartet_half X Y r p q base curve nearT.1 h₁ h₂ rn pn qn
      refine ⟨R,S,⟨m,base,Rat.div_mul_cancel (by intro z; apply base; grind),rfl,?_⟩,half⟩
      dsimp [S]
      grind

/-- Coordinate form of the single-step 2-descent condition used by
Quartet.TwoDescent. Its translation and halving concern the same
point; group-API identification, saturation and height are separate. -/
theorem coordinate_two_descent (x y : Rat) (curve : y^2=E x) (yn : y.num≠0) :
    ∃ X Y, TorsionShift x y X Y ∧ Y^2=E X ∧ RelativeDoubleChart X Y := by
  obtain ⟨X,Y,shift,on,cls⟩ := reduce_eight_classes x y curve yn
  exact ⟨X,Y,shift,on,half_reduced on cls⟩

end StrongRudin.Quartet.Pilot0124.TorsionReduction

#print axioms StrongRudin.Quartet.Pilot0124.TorsionReduction.half_unit_class
#print axioms StrongRudin.Quartet.Pilot0124.TorsionReduction.half_reduced
#print axioms StrongRudin.Quartet.Pilot0124.TorsionReduction.coordinate_two_descent
#print axioms StrongRudin.Quartet.Pilot0124.TorsionReduction.MinusTChart.onCurve
