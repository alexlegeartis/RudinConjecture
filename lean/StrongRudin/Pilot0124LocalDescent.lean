import Lean
set_option autoImplicit false
namespace StrongRudin.Quartet.Pilot0124.LocalDescent

def admissible (a b c : Int) : Bool :=
  [(1,1,1),(2,1,2),(3,2,6),(6,2,3),
   (-1,-2,2),(-2,-2,1),(-3,-1,3),(-6,-1,6)].contains (a,b,c)

def candidates : List (Int × Int × Int) :=
  [(1,1,1),(1,2,2),(2,1,2),(2,2,1),(3,1,3),(3,2,6),(6,1,6),(6,2,3),
   (-1,-1,1),(-1,-2,2),(-2,-1,2),(-2,-2,1),
   (-3,-1,3),(-3,-2,6),(-6,-1,6),(-6,-2,3)]

def SquareResidue (n : Int) : Prop := n=0 ∨ n=1 ∨ n=4

private theorem square_residue (n : Int) :
    SquareResidue ((n*n)%8) ∧ (n%2≠0 → (n*n)%8=1) := by
  have h0 : 0≤n%8 := Int.emod_nonneg _ (by decide)
  have h8 : n%8<8 := Int.emod_lt_of_pos _ (by decide)
  let I : Fin 8 := ⟨(n%8).toNat,by omega⟩
  have F : ∀ r : Fin 8, SquareResidue (((r.val:Int)*r.val)%8) ∧
    ((((r.val:Int)%2)≠0) → ((r.val:Int)*r.val)%8=1) := by
    unfold SquareResidue
    decide +kernel
  have E : (I.val:Int)=n%8 := Int.toNat_of_nonneg h0
  have G := F I
  rw [E,← Int.mul_emod] at G
  have parity : n%8%2=n%2 := by omega
  rwa [parity] at G



def R (i : Fin 3) : Int := if i.val=0 then 0 else if i.val=1 then 1 else 4
private theorem represent {n : Int} (h : SquareResidue n) : ∃ i : Fin 3, R i=n := by
  rcases h with rfl|rfl|rfl
  · exact ⟨0,by decide⟩
  · exact ⟨1,by decide⟩
  · exact ⟨2,by decide⟩

def accepts (a b c : Int) : Prop :=
  ∀ w x y z : Fin 3,
    (R w=1 ∨ R x=1 ∨ R y=1 ∨ R z=1) →
    (b*R y)%8=(a*R x+2*R w)%8 →
    (c*R z)%8=(a*R x+6*R w)%8 → admissible a b c=true

def testCandidate (d : Int × Int × Int) : Bool := decide (
  ∀ w x y z : Fin 3,
    (R w=1 ∨ R x=1 ∨ R y=1 ∨ R z=1) →
    (d.2.1*R y)%8=(d.1*R x+2*R w)%8 →
    (d.2.2*R z)%8=(d.1*R x+6*R w)%8 → admissible d.1 d.2.1 d.2.2=true)

theorem local_certificate : candidates.all testCandidate=true := by decide +kernel

theorem locally_allowed {a b c w x y z : Int}
    (support : (a,b,c) ∈ candidates)
    (pr : w%2≠0 ∨ x%2≠0 ∨ y%2≠0 ∨ z%2≠0)
    (e2 : b*(y*y)=a*(x*x)+2*(w*w)) (e6 : c*(z*z)=a*(x*x)+6*(w*w)) :
    admissible a b c=true := by
  obtain ⟨rw,hw⟩ := represent (square_residue w).1
  obtain ⟨rx,hx⟩ := represent (square_residue x).1
  obtain ⟨ry,hy⟩ := represent (square_residue y).1
  obtain ⟨rz,hz⟩ := represent (square_residue z).1
  have G := List.all_eq_true.mp local_certificate _ support
  have H : accepts a b c := by
    unfold accepts
    exact of_decide_eq_true G
  apply H rw rx ry rz
  · obtain h|h|h|h := pr
    · exact Or.inl (hw.trans ((square_residue w).2 h))
    · exact Or.inr (Or.inl (hx.trans ((square_residue x).2 h)))
    · exact Or.inr (Or.inr (Or.inl (hy.trans ((square_residue y).2 h))))
    · exact Or.inr (Or.inr (Or.inr (hz.trans ((square_residue z).2 h))))
  · have e := congrArg (fun n : Int => n%8) e2
    rw [Int.mul_emod b (y*y),Int.add_emod (a*(x*x)) (2*(w*w)),
      Int.mul_emod a (x*x),Int.mul_emod 2 (w*w)] at e
    rw [hy,hx,hw,Int.mul_emod b ((y*y)%8),
      Int.add_emod (a*((x*x)%8)) (2*((w*w)%8)),
      Int.mul_emod a ((x*x)%8),Int.mul_emod 2 ((w*w)%8)]
    simpa only [Int.emod_emod] using e
  · have e := congrArg (fun n : Int => n%8) e6
    rw [Int.mul_emod c (z*z),Int.add_emod (a*(x*x)) (6*(w*w)),
      Int.mul_emod a (x*x),Int.mul_emod 6 (w*w)] at e
    rw [hz,hx,hw,Int.mul_emod c ((z*z)%8),
      Int.add_emod (a*((x*x)%8)) (6*((w*w)%8)),
      Int.mul_emod a ((x*x)%8),Int.mul_emod 6 ((w*w)%8)]
    simpa only [Int.emod_emod] using e

/-- The exact quotient-free tangent identity for the x-coordinate of a double. -/
theorem tangent_square (x y m x2 : Rat) (hc : y^2=x*(x+2)*(x+6))
    (line : (2*y)*m=3*x^2+16*x+12) (hx2 : x2=m^2-8-2*x) :
    (2*y)^2*x2=(x^2-12)^2 := by
  rw [hx2]
  calc
    (2*y)^2*(m^2-8-2*x) = ((2*y)*m)^2-(2*y)^2*(8+2*x) := by grind
    _ = (x^2-12)^2 := by rw [line]; grind

theorem square_two_forces_even {a b : Int} (h : a*a=2*(b*b)) :
    a%2=0 ∧ b%2=0 := by
  have A := square_residue a
  have B := square_residue b
  by_cases hb : b%2=0
  · refine ⟨?_,hb⟩
    by_cases ha : a%2=0
    · exact ha
    have ea := A.2 ha
    rw [h,Int.mul_emod] at ea
    omega
  · have eb := B.2 hb
    have ea : (a*a)%8=2 := by rw [h,Int.mul_emod,eb]; decide
    unfold SquareResidue at A
    rcases A.1 with H|H|H <;> omega

#print axioms tangent_square
#print axioms square_two_forces_even
#print axioms local_certificate
#print axioms locally_allowed
set_option maxHeartbeats 0 in
theorem explicit_half (r s t : Rat) (hs : s^2=r^2+2) (ht : t^2=r^2+6) :
    let x := r^2
    let y := -(r*s*t)
    let qx := x+(r*s+r*t+s*t)
    let qy := -((r+s)*(r+t)*(s+t))
    let m := -(r+s+t)
    qy≠0 ∧ qy^2=qx*(qx+2)*(qx+6) ∧
      (2*qy)*m=3*qx^2+16*qx+12 ∧
      x=m^2-8-2*qx ∧ y=m*(qx-x)-qy := by
  dsimp only
  have hrs : r+s ≠ 0 := by intro h; grind
  have hrt : r+t ≠ 0 := by intro h; grind
  have hst : s+t ≠ 0 := by intro h; grind
  constructor
  · grind
  · constructor
    · have e₁ : r^2+(r*s+r*t+s*t)=(r+s)*(r+t) := by grind
      have e₂ : r^2+(r*s+r*t+s*t)+2=(r+s)*(s+t) := by grind
      have e₃ : r^2+(r*s+r*t+s*t)+6=(r+t)*(s+t) := by grind
      rw [e₂,e₃,e₁]
      grind
    · constructor
      · grind
      · constructor <;> grind

#print axioms explicit_half
set_option maxHeartbeats 0 in
theorem secant_polynomial (X Y m : Rat)
    (hX : X≠2) (hc : Y^2=X*(X+2)*(X+6)) (hm : m*(X-2)=Y+8) :
    let R := m^2-10-X
    let ν := -8-2*m
    ∀ u : Rat, u*(u+2)*(u+6)-(m*u+ν)^2=(u-X)*(u-2)*(u-R) := by
  let R := m^2-10-X
  let ν : Rat := -8-2*m
  let C : Rat := 12-2*m*ν-(2*X+2*R+X*R)
  let D : Rat := 2*X*R-ν^2
  have identity (u : Rat) :
      u*(u+2)*(u+6)-(m*u+ν)^2-(u-X)*(u-2)*(u-R)=C*u+D := by
    dsimp [C,D,R,ν]
    grind
  have eqY : m*X+ν=Y := by dsimp [ν]; grind
  have eqT : m*2+ν = -8 := by dsimp [ν]; grind
  have p : C*X+D=0 := by rw [← identity X,eqY]; grind
  have q : C*2+D=0 := by rw [← identity 2,eqT]; grind
  have z : C*(X-2)=0 := by grind
  have hc0 : C=0 := (Rat.mul_eq_zero.mp z).resolve_right (by grind)
  intro u
  have hd0 : D=0 := by grind
  have I := identity u
  rw [hc0,hd0] at I
  grind

/-- The subtraction-by-T secant has three individually witnessed squares. -/
theorem secant_square_roots (X Y m r s t : Rat)
    (hX : X≠2) (hc : Y^2=X*(X+2)*(X+6)) (hm : m*(X-2)=Y+8)
    (hr : X=2*r^2) (hs : X+2=4*s^2) (ht : X+6=8*t^2)
    (rn : r≠0) (sn : s≠0) (tn : t≠0) :
    let R := m^2-10-X
    ∃ a b c : Rat, a^2=R ∧ b^2=R+2 ∧ c^2=R+6 := by
  let R := m^2-10-X
  let ν : Rat := -8-2*m
  let a := ν/(2*r)
  let b := (ν-2*m)/(4*s)
  let c := (ν-6*m)/(8*t)
  have da : 2*r≠0 := fun h => (Rat.mul_eq_zero.mp h).elim (by decide) rn
  have db : 4*s≠0 := fun h => (Rat.mul_eq_zero.mp h).elim (by decide) sn
  have dc : 8*t≠0 := fun h => (Rat.mul_eq_zero.mp h).elim (by decide) tn
  have A : a*(2*r)=ν := Rat.div_mul_cancel da
  have B : b*(4*s)=ν-2*m := Rat.div_mul_cancel db
  have C : c*(8*t)=ν-6*m := Rat.div_mul_cancel dc
  have L := secant_polynomial X Y m hX hc hm
  refine ⟨a,b,c,?_,?_,?_⟩
  · have L0 := L 0
    change 0*(0+2)*(0+6)-(m*0+ν)^2=(0-X)*(0-2)*(0-R) at L0
    have sc : (a^2-R)*((2*r)^2)=0 := by
      calc
        (a^2-R)*((2*r)^2) = (a*(2*r))^2-R*4*r^2 := by grind
        _ = 0 := by rw [A]; grind
    exact (by
      have h0 := (Rat.mul_eq_zero.mp sc).resolve_right (by
        rw [show (2*r)^2=(2*r)*(2*r) by grind]
        exact fun H => (Rat.mul_eq_zero.mp H).elim da da)
      grind)
  · have L2 := L (-2)
    change (-2)*(-2+2)*(-2+6)-(m*(-2)+ν)^2=(-2-X)*(-2-2)*(-2-R) at L2
    have sc : (b^2-(R+2))*((4*s)^2)=0 := by
      calc
        (b^2-(R+2))*((4*s)^2) = (b*(4*s))^2-(R+2)*16*s^2 := by grind
        _ = 0 := by rw [B]; grind
    exact (by
      have h0 := (Rat.mul_eq_zero.mp sc).resolve_right (by
        rw [show (4*s)^2=(4*s)*(4*s) by grind]
        exact fun H => (Rat.mul_eq_zero.mp H).elim db db)
      grind)
  · have L6 := L (-6)
    change (-6)*(-6+2)*(-6+6)-(m*(-6)+ν)^2=(-6-X)*(-6-2)*(-6-R) at L6
    have sc : (c^2-(R+6))*((8*t)^2)=0 := by
      calc
        (c^2-(R+6))*((8*t)^2) = (c*(8*t))^2-(R+6)*64*t^2 := by grind
        _ = 0 := by rw [C]; grind
    exact (by
      have h0 := (Rat.mul_eq_zero.mp sc).resolve_right (by
        rw [show (8*t)^2=(8*t)*(8*t) by grind]
        exact fun H => (Rat.mul_eq_zero.mp H).elim dc dc)
      grind)
#print axioms secant_polynomial
#print axioms secant_square_roots
set_option maxHeartbeats 0 in
/-- A signed quartet yields an explicit half of the coordinate secant P - T.
The displayed tangent equations are ready for the actual group API. -/
theorem signed_quartet_half (X Y r s t : Rat)
    (hX : X≠2) (hc : Y^2=X*(X+2)*(X+6))
    (hr : X=2*r^2) (hs : X+2=4*s^2) (ht : X+6=8*t^2)
    (rn : r≠0) (sn : s≠0) (tn : t≠0) :
    let m := (Y+8)/(X-2)
    let R := m^2-10-X
    let S := -(m*(R-2)-8)
    ∃ qx qy lam : Rat, qy≠0 ∧ qy^2=qx*(qx+2)*(qx+6) ∧
      (2*qy)*lam=3*qx^2+16*qx+12 ∧
      R=lam^2-8-2*qx ∧ S=lam*(qx-R)-qy := by
  let m := (Y+8)/(X-2)
  let R := m^2-10-X
  let S := -(m*(R-2)-8)
  have hn : X-2≠0 := by grind
  have hm : m*(X-2)=Y+8 := Rat.div_mul_cancel hn
  obtain ⟨a,b,c,e0,e2,e6⟩ := secant_square_roots X Y m r s t hX hc hm hr hs ht rn sn tn
  change a^2=R at e0
  change b^2=R+2 at e2
  change c^2=R+6 at e6
  have hsC : S^2=R*(R+2)*(R+6) := by
    have H := secant_polynomial X Y m hX hc hm R
    change R*(R+2)*(R+6)-(m*R+(-8-2*m))^2=(R-X)*(R-2)*(R-R) at H
    dsimp [S]
    grind
  have eS : (S+a*b*c)*(S-a*b*c)=0 := by
    calc
      (S+a*b*c)*(S-a*b*c)=S^2-a^2*b^2*c^2 := by grind
      _=0 := by rw [hsC,e0,e2,e6]; grind
  have finish (u : Rat) (eu : u^2=R) (ey : S=-(u*b*c)) :
      ∃ qx qy lam : Rat, qy≠0 ∧ qy^2=qx*(qx+2)*(qx+6) ∧
        (2*qy)*lam=3*qx^2+16*qx+12 ∧
        R=lam^2-8-2*qx ∧ S=lam*(qx-R)-qy := by
    have bu : b^2=u^2+2 := by rw [eu]; exact e2
    have cu : c^2=u^2+6 := by rw [eu]; exact e6
    have H := explicit_half u b c bu cu
    let qx := u^2+(u*b+u*c+b*c)
    let qy := -((u+b)*(u+c)*(b+c))
    let lam := -(u+b+c)
    change qy≠0 ∧ qy^2=qx*(qx+2)*(qx+6) ∧
      (2*qy)*lam=3*qx^2+16*qx+12 ∧
      u^2=lam^2-8-2*qx ∧ -(u*b*c)=lam*(qx-u^2)-qy at H
    rw [eu,← ey] at H
    exact ⟨qx,qy,lam,H⟩
  rcases Rat.mul_eq_zero.mp eS with h|h
  · exact finish a e0 (by grind)
  · exact finish (-a) (by grind) (by grind)

#print axioms signed_quartet_half
end StrongRudin.Quartet.Pilot0124.LocalDescent
