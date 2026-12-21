import StrongRudin.Pilot0124SignedClasses

/-! Explicit shape-0124 two-descent step. These are the exact
secant coordinates, not an assumption about an elliptic group law. -/
namespace StrongRudin.Quartet.Pilot0124.TorsionReduction

open LocalDescent SignedClasses

abbrev E (x : Rat) : Rat := x*(x+2)*(x+6)

def IsTorsionRoot (e : Rat) : Prop := e=0 ∨ e= -2 ∨ e= -6

structure Secant (e x y X Y : Rat) : Prop where
  torsion : IsTorsionRoot e
  distinct : x ≠ e
  line : ∃ m : Rat, m*(x-e)=y ∧ X=m^2-8-x-e ∧ Y=m*(e-X)
  onCurve : Y^2=E X

def TorsionShift (x y X Y : Rat) : Prop :=
    (X=x ∧ Y=y) ∨ ∃ e, Secant e x y X Y

private theorem secant_core {e x y : Rat} (root : IsTorsionRoot e)
    (h : y^2=E x) (neq : x≠e) :
    let m := y/(x-e)
    let X := m^2-8-x-e
    let Y := m*(e-X)
    Secant e x y X Y ∧ (X-e)*(x-e)=3*e^2+16*e+12 := by
  let m := y/(x-e)
  let X := m^2-8-x-e
  let Y := m*(e-X)
  have N : x-e≠0 := by intro t; apply neq; grind
  have L : m*(x-e)=y := Rat.div_mul_cancel N
  have er : E e=0 := by
    rcases root with rfl|rfl|rfl <;> decide +kernel
  have f (u : Rat) : E u = (u-e)*(u^2+(8+e)*u+(e^2+8*e+12)) := by
    change e*(e+2)*(e+6)=0 at er
    change u*(u+2)*(u+6) = _
    grind
  have q : (x-e)*(x-e)*m^2=(x-e)*(x^2+(8+e)*x+(e^2+8*e+12)) := by
    calc
      _=(m*(x-e))^2 := by grind
      _=E x := by rw [L,h]
      _=_ := f x
  have q' : (x-e)*m^2=x^2+(8+e)*x+(e^2+8*e+12) := by
    have q0 : (x-e)*((x-e)*m^2-(x^2+(8+e)*x+(e^2+8*e+12)))=0 := by grind
    have qr := (Rat.mul_eq_zero.mp q0).resolve_left N
    grind
  have a : (X-e)*(x-e)=3*e^2+16*e+12 := by
    dsimp [X]
    grind
  have B : Y^2=E X := by
    rw [f X]
    dsimp [Y]
    have qq : m^2*(X-e)=X^2+(8+e)*X+(e^2+8*e+12) := by
      have xeq : x=m^2-8-X-e := by dsimp [X]; grind
      rw [xeq] at a
      grind
    grind
  exact ⟨⟨root,neq,⟨m,L,rfl,rfl⟩,B⟩,a⟩

theorem shift_zero {x y : Rat} (h : y^2=E x) (neq : x≠0) :
    ∃ X Y, TorsionShift x y X Y ∧ Y^2=E X ∧
      X*x=12 ∧ (X+2)*x=2*(x+6) ∧ (X+6)*x=6*(x+2) := by
  let m := y/(x-0)
  let X := m^2-8-x-0
  let Y := m*(0-X)
  obtain ⟨S,cross⟩ := secant_core (Or.inl rfl : IsTorsionRoot 0) h neq
  change Secant 0 x y X Y at S
  change (X-0)*(x-0)=3*(0:Rat)^2+16*0+12 at cross
  refine ⟨X,Y,Or.inr ⟨0,S⟩,S.onCurve,?_,?_,?_⟩ <;> grind

theorem shift_two {x y : Rat} (h : y^2=E x) (neq : x≠ -2) :
    ∃ X Y, TorsionShift x y X Y ∧ Y^2=E X ∧
      X*(x+2)= -2*(x+6) ∧ (X+2)*(x+2)= -8 ∧ (X+6)*(x+2)=4*x := by
  let m := y/(x-(-2))
  let X := m^2-8-x-(-2)
  let Y := m*((-2)-X)
  obtain ⟨S,cross⟩ := secant_core (Or.inr (Or.inl rfl) : IsTorsionRoot (-2)) h neq
  change Secant (-2) x y X Y at S
  change (X-(-2))*(x-(-2))=3*(-2:Rat)^2+16*(-2)+12 at cross
  refine ⟨X,Y,Or.inr ⟨-2,S⟩,S.onCurve,?_,?_,?_⟩ <;> grind

theorem shift_six {x y : Rat} (h : y^2=E x) (neq : x≠ -6) :
    ∃ X Y, TorsionShift x y X Y ∧ Y^2=E X ∧
      X*(x+6)= -6*(x+2) ∧ (X+2)*(x+6)= -4*x ∧ (X+6)*(x+6)=24 := by
  let m := y/(x-(-6))
  let X := m^2-8-x-(-6)
  let Y := m*((-6)-X)
  obtain ⟨S,cross⟩ := secant_core (Or.inr (Or.inr rfl) : IsTorsionRoot (-6)) h neq
  change Secant (-6) x y X Y at S
  change (X-(-6))*(x-(-6))=3*(-6:Rat)^2+16*(-6)+12 at cross
  refine ⟨X,Y,Or.inr ⟨-6,S⟩,S.onCurve,?_,?_,?_⟩ <;> grind

def IsUnitOrT (X : Rat) : Prop :=
  ∃ r s t : Rat, r≠0 ∧ s≠0 ∧ t≠0 ∧
    ((X=r^2 ∧ X+2=s^2 ∧ X+6=t^2) ∨
     (X=2*r^2 ∧ X+2=s^2 ∧ X+6=2*t^2))

private theorem divided_square {X c u v : Rat} (nonzero : v≠0)
    (cross : X*v^2=c*u^2) : X=c*(u/v)^2 := by
  have d : u/v*v=u := Rat.div_mul_cancel nonzero
  have h : (X-c*(u/v)^2)*v^2=0 := by grind
  have nz : v^2≠0 := by
    rw [show v^2=v*v by grind]
    intro t
    exact (Rat.mul_eq_zero.mp t).elim nonzero nonzero
  have e := (Rat.mul_eq_zero.mp h).resolve_right nz
  grind

private theorem divided_nonzero {u v : Rat} (n : u≠0) (d : v≠0) : u/v≠0 := by
  intro q
  have h : u/v*v=u := Rat.div_mul_cancel d
  rw [q,Rat.zero_mul] at h
  exact n h.symm

private theorem fourteen {r : Rat} (h : r≠0) : 2*r≠0 := by
  intro k
  exact (Rat.mul_eq_zero.mp k).elim (by decide) h

private theorem decode_class {a b c : Int} (ok : admissible a b c=true) :
    (a,b,c)=(1,1,1) ∨ (a,b,c)=(2,1,2) ∨
    (a,b,c)=(3,2,6) ∨ (a,b,c)=(6,2,3) ∨
    (a,b,c)=(-1,-2,2) ∨ (a,b,c)=(-2,-2,1) ∨
    (a,b,c)=(-3,-1,3) ∨ (a,b,c)=(-6,-1,6) := by
  simpa only [admissible,List.contains_iff_mem,List.mem_cons,List.not_mem_nil,or_false] using ok

theorem reduce_eight_classes (x y : Rat) (curve : y^2=E x) (yn : y.num≠0) :
    ∃ X Y, TorsionShift x y X Y ∧ Y^2=E X ∧ IsUnitOrT X := by
  obtain ⟨a,b,c,r,s,t,ok,rn,sn,tn,A,B,C⟩ := rational_factors x y curve yn
  have nonY : y≠0 := by intro z; apply yn; rw [z]; rfl
  have notRoot (e : Rat) (zero : E e=0) : x≠e := by
    intro z
    have zz : y*y=0 := by
      calc
        y*y=y^2 := by grind
        _=E x := curve
        _=0 := by rw [z,zero]
    exact nonY ((Rat.mul_eq_zero.mp zz).elim id id)
  have n0 : x≠0 := notRoot 0 (by decide +kernel)
  have n2 : x≠ -2 := notRoot (-2) (by decide +kernel)
  have n6 : x≠ -6 := notRoot (-6) (by decide +kernel)
  rcases decode_class ok with h|h|h|h|h|h|h|h
  · have a1 : a=1 := congrArg Prod.fst h
    have b1 : b=1 := congrArg (fun p => p.2.1) h
    have c1 : c=1 := congrArg (fun p => p.2.2) h
    rw [a1] at A; rw [b1] at B; rw [c1] at C
    exact ⟨x,y,Or.inl ⟨rfl,rfl⟩,curve,r,s,t,rn,sn,tn,Or.inl ⟨by grind,by grind,by grind⟩⟩
  · have a1 : a=2 := congrArg Prod.fst h
    have b1 : b=1 := congrArg (fun p => p.2.1) h
    have c1 : c=2 := congrArg (fun p => p.2.2) h
    rw [a1] at A; rw [b1] at B; rw [c1] at C
    exact ⟨x,y,Or.inl ⟨rfl,rfl⟩,curve,r,s,t,rn,sn,tn,Or.inr ⟨by grind,by grind,by grind⟩⟩
  · have a1 : a=3 := congrArg Prod.fst h
    have b1 : b=2 := congrArg (fun p => p.2.1) h
    have c1 : c=6 := congrArg (fun p => p.2.2) h
    rw [a1] at A; rw [b1] at B; rw [c1] at C
    obtain ⟨X,Y,shift,hY,e0,e2,e6⟩ := shift_zero curve n0
    refine ⟨X,Y,shift,hY,2/r,(2*t)/r,(2*s)/r,divided_nonzero (by decide) rn,
      divided_nonzero (fourteen tn) rn,divided_nonzero (fourteen sn) rn,Or.inl ⟨?_,?_,?_⟩⟩
    · have e := divided_square rn (show X*r^2=1*2^2 by grind)
      simpa only [Rat.one_mul] using e
    · have e := divided_square rn (show (X+2)*r^2=1*(2*t)^2 by grind)
      simpa only [Rat.one_mul] using e
    · have e := divided_square rn (show (X+6)*r^2=1*(2*s)^2 by grind)
      simpa only [Rat.one_mul] using e
  · have a1 : a=6 := congrArg Prod.fst h
    have b1 : b=2 := congrArg (fun p => p.2.1) h
    have c1 : c=3 := congrArg (fun p => p.2.2) h
    rw [a1] at A; rw [b1] at B; rw [c1] at C
    obtain ⟨X,Y,shift,hY,e0,e2,e6⟩ := shift_zero curve n0
    refine ⟨X,Y,shift,hY,1/r,t/r,s/r,divided_nonzero (by decide) rn,
      divided_nonzero tn rn,divided_nonzero sn rn,Or.inr ⟨?_,?_,?_⟩⟩
    · exact divided_square rn (show X*r^2=2*1^2 by grind)
    · have e := divided_square rn (show (X+2)*r^2=1*t^2 by grind)
      simpa only [Rat.one_mul] using e
    · exact divided_square rn (show (X+6)*r^2=2*s^2 by grind)
  · have a1 : a= -1 := congrArg Prod.fst h
    have b1 : b= -2 := congrArg (fun p => p.2.1) h
    have c1 : c=2 := congrArg (fun p => p.2.2) h
    rw [a1] at A; rw [b1] at B; rw [c1] at C
    obtain ⟨X,Y,shift,hY,e0,e2,e6⟩ := shift_two curve n2
    refine ⟨X,Y,shift,hY,t/s,2/s,r/s,divided_nonzero tn sn,
      divided_nonzero (by decide) sn,divided_nonzero rn sn,Or.inr ⟨?_,?_,?_⟩⟩
    · exact divided_square sn (show X*s^2=2*t^2 by grind)
    · have e := divided_square sn (show (X+2)*s^2=1*2^2 by grind)
      simpa only [Rat.one_mul] using e
    · exact divided_square sn (show (X+6)*s^2=2*r^2 by grind)
  · have a1 : a= -2 := congrArg Prod.fst h
    have b1 : b= -2 := congrArg (fun p => p.2.1) h
    have c1 : c=1 := congrArg (fun p => p.2.2) h
    rw [a1] at A; rw [b1] at B; rw [c1] at C
    obtain ⟨X,Y,shift,hY,e0,e2,e6⟩ := shift_two curve n2
    refine ⟨X,Y,shift,hY,t/s,2/s,(2*r)/s,divided_nonzero tn sn,
      divided_nonzero (by decide) sn,divided_nonzero (fourteen rn) sn,Or.inl ⟨?_,?_,?_⟩⟩
    · have e := divided_square sn (show X*s^2=1*t^2 by grind)
      simpa only [Rat.one_mul] using e
    · have e := divided_square sn (show (X+2)*s^2=1*2^2 by grind)
      simpa only [Rat.one_mul] using e
    · have e := divided_square sn (show (X+6)*s^2=1*(2*r)^2 by grind)
      simpa only [Rat.one_mul] using e
  · have a1 : a= -3 := congrArg Prod.fst h
    have b1 : b= -1 := congrArg (fun p => p.2.1) h
    have c1 : c=3 := congrArg (fun p => p.2.2) h
    rw [a1] at A; rw [b1] at B; rw [c1] at C
    obtain ⟨X,Y,shift,hY,e0,e2,e6⟩ := shift_six curve n6
    refine ⟨X,Y,shift,hY,s/t,(2*r)/t,2/t,divided_nonzero sn tn,
      divided_nonzero (fourteen rn) tn,divided_nonzero (by decide) tn,Or.inr ⟨?_,?_,?_⟩⟩
    · exact divided_square tn (show X*t^2=2*s^2 by grind)
    · have e := divided_square tn (show (X+2)*t^2=1*(2*r)^2 by grind)
      simpa only [Rat.one_mul] using e
    · exact divided_square tn (show (X+6)*t^2=2*2^2 by grind)
  · have a1 : a= -6 := congrArg Prod.fst h
    have b1 : b= -1 := congrArg (fun p => p.2.1) h
    have c1 : c=6 := congrArg (fun p => p.2.2) h
    rw [a1] at A; rw [b1] at B; rw [c1] at C
    obtain ⟨X,Y,shift,hY,e0,e2,e6⟩ := shift_six curve n6
    refine ⟨X,Y,shift,hY,s/t,(2*r)/t,2/t,divided_nonzero sn tn,
      divided_nonzero (fourteen rn) tn,divided_nonzero (by decide) tn,Or.inl ⟨?_,?_,?_⟩⟩
    · have e := divided_square tn (show X*t^2=1*s^2 by grind)
      simpa only [Rat.one_mul] using e
    · have e := divided_square tn (show (X+2)*t^2=1*(2*r)^2 by grind)
      simpa only [Rat.one_mul] using e
    · have e := divided_square tn (show (X+6)*t^2=1*2^2 by grind)
      simpa only [Rat.one_mul] using e

end StrongRudin.Quartet.Pilot0124.TorsionReduction

#print axioms StrongRudin.Quartet.Pilot0124.TorsionReduction.shift_zero
#print axioms StrongRudin.Quartet.Pilot0124.TorsionReduction.shift_two
#print axioms StrongRudin.Quartet.Pilot0124.TorsionReduction.shift_six
#print axioms StrongRudin.Quartet.Pilot0124.TorsionReduction.reduce_eight_classes
