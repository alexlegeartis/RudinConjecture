import StrongRudin.Pilot0124CoordinateDescent
import StrongRudin.Pilot0124HeightTelescope
import StrongRudin.Pilot0124ChordUpper

/-! Finite projective heights on the literal 0124 charts. The
canonical Rat numerator and denominator are compared with the
already certified cancellation bounds. -/
namespace StrongRudin.Quartet.Pilot0124.InverseHeight

open TorsionReduction

def H (x : Rat) : Nat := max x.num.natAbs x.den

theorem H_pos (x : Rat) : 0<H x :=
  Nat.lt_of_lt_of_le x.den_pos (Nat.le_max_right _ _)

private theorem intCast_ne {n : Int} (en : n≠0) : (n:Rat)≠0 :=
  fun e => en (Rat.intCast_inj.mp (e.trans Rat.intCast_zero.symm))

private theorem rational_of_cross {u : Rat} {a b : Int}
    (nz : b≠0) (eq : u*(b:Rat)=(a:Rat)) :
    u=Rat.divInt a b := by
  have nb := intCast_ne nz
  have z : Rat.divInt a b*(b:Rat)=(a:Rat) := by
    rw [Rat.divInt_eq_div]
    exact Rat.div_mul_cancel nb
  have e : (u-Rat.divInt a b)*(b:Rat)=0 := by grind
  have ee := (Rat.mul_eq_zero.mp e).resolve_right nb
  grind

theorem height_divInt {a b : Int} (bn : b≠0) :
    H (Rat.divInt a b) = ChordCancellation.reducedSize a b := by
  let g := Int.gcd a b
  have gd : (g:Int)∣a := Int.gcd_dvd_left _ _
  have sgd : (g:Int)∣b.sign*a := by
    obtain ⟨d,dd⟩ := gd
    refine ⟨b.sign*d,?_⟩
    grind
  unfold H ChordCancellation.reducedSize ChordCancellation.size
  rw [Rat.num_divInt,Rat.den_divInt,if_neg bn,Int.gcd_comm b a,
    Int.natAbs_ediv_of_dvd sgd,Int.natAbs_ediv_of_dvd gd,
    Int.natAbs_ediv_of_dvd (Int.gcd_dvd_right a b),Int.natAbs_mul,
    Int.natAbs_sign_of_ne_zero bn,Nat.one_mul]
  simp only [Int.natAbs_natCast]

theorem height_divInt_raw {a b : Int} (bn : b≠0) :
    H (Rat.divInt a b) ≤ max a.natAbs b.natAbs := by
  rw [height_divInt bn]
  unfold ChordCancellation.reducedSize ChordCancellation.size
  rw [Int.natAbs_ediv_of_dvd (Int.gcd_dvd_left a b),
    Int.natAbs_ediv_of_dvd (Int.gcd_dvd_right a b),Int.natAbs_natCast]
  exact Nat.max_le.mpr ⟨Nat.le_trans (Nat.div_le_self ..) (Nat.le_max_left _ _),
    Nat.le_trans (Nat.div_le_self ..) (Nat.le_max_right _ _)⟩

private theorem scaled_abs (x z a b : Int) :
    a.natAbs+b.natAbs≤18 →
    (a*x+b*z).natAbs≤18*(max x.natAbs z.natAbs) := by
  intro c
  have ax := Nat.mul_le_mul_left a.natAbs (Nat.le_max_left x.natAbs z.natAbs)
  have bz := Nat.mul_le_mul_left b.natAbs (Nat.le_max_right x.natAbs z.natAbs)
  have tri := Int.natAbs_add_le (a*x) (b*z)
  rw [Int.natAbs_mul,Int.natAbs_mul] at tri
  have tot := Nat.le_trans tri (Nat.add_le_add ax bz)
  rw [← Nat.add_mul] at tot
  exact Nat.le_trans tot (Nat.mul_le_mul_right _ c)

private theorem cross_of_chart {e x y X Y : Rat} (on : y^2=E x)
    (S : Secant e x y X Y) : (X-e)*(x-e)=3*e^2+16*e+12 := by
  have z : E e=0 := by rcases S.torsion with h|h|h <;> rw [h] <;> decide +kernel
  have er : e*(e+2)*(e+6)=0 := z
  obtain ⟨m,line,hX,_⟩ := S.line
  have neq : (x-e)≠0 := by intro r; apply S.distinct; grind
  have F : E x=(x-e)*(x^2+(8+e)*x+(e^2+8*e+12)) := by unfold E; grind
  have c : (x-e)*((x-e)*m^2-(x^2+(8+e)*x+(e^2+8*e+12)))=0 := by grind
  have g := (Rat.mul_eq_zero.mp c).resolve_left neq
  grind

private theorem mobius_height (x X : Rat) (e : Int)
    (allowed : e=0 ∨ e= -2 ∨ e= -6)
    (cross : (X-(e:Rat))*(x-(e:Rat))=3*(e:Rat)^2+16*(e:Rat)+12) :
    H X≤18*H x := by
  let a := x.num
  let b : Int := x.den
  let u := e*a+(2*e^2+16*e+12)*b
  let v := a-e*b
  have pb : (b:Rat)≠0 := by
    apply intCast_ne
    have := x.den_nz
    dsimp [b]; omega
  have repr : x*(b:Rat)=(a:Rat) := by
    rw [← Rat.num_divInt_den x,Rat.divInt_eq_div]
    exact Rat.div_mul_cancel pb
  have cv : (v:Rat)=(x-(e:Rat))*(b:Rat) := by
    simp only [v,Rat.intCast_sub,Rat.intCast_mul]
    grind
  have nv : v≠0 := by
    intro n
    have p : x-(e:Rat)≠0 := by
      intro z
      rw [z,Rat.mul_zero] at cross
      rcases allowed with er|er|er <;> rw [er] at cross <;>
        exact (by decide +kernel : ¬ 0=3*((_ : Int):Rat)^2+16*((_ : Int):Rat)+12) cross
    rw [n,Rat.intCast_zero] at cv
    exact (fun h=> (Rat.mul_eq_zero.mp h).elim p pb) cv.symm
  have cu : X*(v:Rat)=(u:Rat) := by
    rw [cv]
    simp only [u,Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat]
    grind
  rw [rational_of_cross nv cu]
  have ch := height_divInt_raw (a := u) nv
  have M : max a.natAbs b.natAbs=H x := by simp [a,b,H]
  rw [← M]
  rcases allowed with rfl|rfl|rfl
  · have eu : u=0*a+12*b := by dsimp [u] <;> grind
    have ev : v=1*a+0*b := by dsimp [v] <;> grind
    exact Nat.le_trans ch (by
      rw [eu,ev]
      exact Nat.max_le.mpr ⟨scaled_abs a b 0 12 (by decide),scaled_abs a b 1 0 (by decide)⟩)
  · have eu : u=(-2)*a+(-12)*b := by dsimp [u] <;> grind
    have ev : v=1*a+2*b := by dsimp [v] <;> grind
    exact Nat.le_trans ch (by
      rw [eu,ev]
      exact Nat.max_le.mpr ⟨scaled_abs a b (-2) (-12) (by decide),scaled_abs a b 1 2 (by decide)⟩)
  · have eu : u=(-6)*a+(-12)*b := by dsimp [u] <;> grind
    have ev : v=1*a+6*b := by dsimp [v] <;> grind
    exact Nat.le_trans ch (by
      rw [eu,ev]
      exact Nat.max_le.mpr ⟨scaled_abs a b (-6) (-12) (by decide),scaled_abs a b 1 6 (by decide)⟩)

theorem torsion_height {x y X Y : Rat} (on : y^2=E x)
    (move : TorsionShift x y X Y) : H X≤18*H x ∧ H x≤18*H X := by
  rcases move with ⟨rfl,rfl⟩|⟨e,h⟩
  · exact ⟨by omega,by omega⟩
  · have rel := cross_of_chart on h
    have go (i : Int) (eq : (i:Rat)=e) (allowed : i=0 ∨ i= -2 ∨ i= -6) :
        H X≤18*H x ∧ H x≤18*H X := by
      rw [← eq] at rel
      exact ⟨mobius_height x X i allowed rel,
        mobius_height X x i allowed ((Rat.mul_comm _ _).trans rel)⟩
    rcases h.torsion with he|he|he
    · exact go 0 (by simpa using he.symm) (Or.inl rfl)
    · exact go (-2) (by simpa using he.symm) (Or.inr (Or.inl rfl))
    · exact go (-6) (by simpa using he.symm) (Or.inr (Or.inr rfl))

end StrongRudin.Quartet.Pilot0124.InverseHeight

#print axioms StrongRudin.Quartet.Pilot0124.InverseHeight.height_divInt
#print axioms StrongRudin.Quartet.Pilot0124.InverseHeight.torsion_height

namespace StrongRudin.Quartet.Pilot0124.InverseHeight

open TorsionReduction

def minusAbscissa (x y : Rat) : Rat := ((y+8)/(x-2))^2-10-x

private theorem canonical_scale (x : Rat) {B k : Nat} (dd : x.den=B^k) :
    x*((B:Rat)^k)=(x.num:Rat) := by
  have den : (x.den:Rat)≠0 := by
    rw [← Rat.intCast_natCast]
    exact intCast_ne (by have := x.den_nz; omega)
  have eq : x*(x.den:Rat)=(x.num:Rat) := by
    calc
      _=(Rat.divInt x.num x.den)*(x.den:Rat) := by rw [Rat.num_divInt_den]
      _=_ := by rw [Rat.divInt_eq_div,Rat.intCast_natCast]; exact Rat.div_mul_cancel den
  simpa only [dd,Rat.natCast_pow] using eq

private theorem coordinate_minus {x y : Rat} (neq : x≠2)
    {B : Nat} (Bp : 0<B) (xd : x.den=B*B) (yd : y.den=B^3)
    (integerCurve : y.num^2=x.num*(x.num+2*(B:Int)^2)*(x.num+6*(B:Int)^2)) :
    minusAbscissa x y =
      Rat.divInt (ChordCancellation.plus x.num y.num B)
        ((ChordCancellation.delta x.num B)^2) := by
  let b : Rat := B
  let A : Rat := x.num
  let C : Rat := y.num
  let d : Int := ChordCancellation.delta x.num B
  let p : Int := ChordCancellation.plus x.num y.num B
  let Z : Rat := (d:Rat)
  let m : Rat := (y+8)/(x-2)
  let R : Rat := minusAbscissa x y
  have Bn : b≠0 := by
    dsimp [b]
    rw [← Rat.intCast_natCast]
    exact intCast_ne (by omega)
  have qx : x*b^2=A := canonical_scale x (dd := by simpa only [Nat.pow_two] using xd)
  have qy : y*b^3=C := canonical_scale y yd
  have dd : Z=(x-2)*b^2 := by
    simp only [Z,d,ChordCancellation.delta,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_pow,
      Rat.intCast_natCast,Rat.intCast_ofNat]
    change A-2*b^2=(x-2)*b^2
    grind
  have xn : x-2≠0 := by intro z; apply neq; grind
  have Zn : Z≠0 := by
    rw [dd]
    intro h
    rcases Rat.mul_eq_zero.mp h with bad|bad
    · exact xn bad
    · rw [show b^2=b*b by grind] at bad
      exact (Rat.mul_eq_zero.mp bad).elim Bn Bn
  have dn : d≠0 := by intro hz; apply Zn; dsimp [Z]; rw [hz,Rat.intCast_zero]
  have line : m*(x-2)=y+8 := Rat.div_mul_cancel xn
  have mb : m*b*Z=C+8*b^3 := by grind
  have ri : R=m^2-10-x := rfl
  have alg : R*Z^2*b^2=(C+8*b^3)^2-(A+10*b^2)*Z^2 := by
    calc
      _ = (m*b*Z)^2-(x*b^2+10*b^2)*Z^2 := by rw [ri]; grind only
      _ = _ := by rw [mb,qx]
  have reflected : (-y.num)^2=x.num*(x.num+2*(B:Int)^2)*(x.num+6*(B:Int)^2) := by
    rw [← integerCurve]
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.neg_mul_neg]
  have cp : (y.num+8*(B:Int)^3)^2-(x.num+10*(B:Int)^2)*d^2=(B:Int)^2*p := by
    have a := ChordCancellation.chord_numerator x.num (-y.num) B reflected
    unfold ChordCancellation.minus at a
    change (y.num+8*(B:Int)^3)^2 -
      (x.num+10*(B:Int)^2)*d^2=(B:Int)^2*(ChordCancellation.raw x.num B+16*y.num*B)
    change (-y.num-8*(B:Int)^3)^2 -
      (x.num+10*(B:Int)^2)*d^2=(B:Int)^2*(ChordCancellation.raw x.num B-16*(-y.num)*B) at a
    grind only
  have cast := congrArg (fun n : Int => (n:Rat)) cp
  simp only [Rat.intCast_add,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_pow,
    Rat.intCast_natCast,Rat.intCast_ofNat] at cast
  change (C+8*b^3)^2-(A+10*b^2)*Z^2=b^2*(p:Rat) at cast
  have B2 : b^2≠0 := by
    rw [show b^2=b*b by grind]
    intro z
    exact (Rat.mul_eq_zero.mp z).elim Bn Bn
  have Aeq : R*Z^2=(p:Rat) := by
    have f : (R*Z^2-(p:Rat))*b^2=0 := by grind
    have g := (Rat.mul_eq_zero.mp f).resolve_right B2
    grind
  have dz : d^2≠0 := Int.pow_ne_zero dn
  apply rational_of_cross dz
  rw [Rat.intCast_pow]
  exact Aeq

theorem chord_pair_heights {x y : Rat} (curve : y^2=E x) (neq : x≠2) :
    H (minusAbscissa x y)*H (minusAbscissa x (-y))≤196*(H x)^2 := by
  obtain ⟨B,Bp,xd,yd,cp,ic⟩ := AffineSupport.denominator_chart x y curve
  have cast : (B:Int)^2=(B:Int)*(B:Int) := by grind
  have ci : y.num^2=x.num*(x.num+2*(B:Int)^2)*(x.num+6*(B:Int)^2) := by
    rw [cast,show y.num^2=y.num*y.num by grind]; exact ic
  have dn : ChordCancellation.delta x.num B≠0 := by
    intro h
    have z := congrArg (fun q : Int => (q:Rat)) h
    simp only [ChordCancellation.delta,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_pow,
        Rat.intCast_natCast,Rat.intCast_ofNat] at z
    have cx : x*(B:Rat)^2=(x.num:Rat) := canonical_scale x
      (dd := by simpa only [Nat.pow_two] using xd)
    rw [← cx] at z
    have zn : (B:Rat)^2≠0 := by
      rw [show (B:Rat)^2=(B:Rat)*(B:Rat) by grind]
      have n : (B:Rat)≠0 := by rw [← Rat.intCast_natCast]; exact intCast_ne (by omega)
      intro z'
      exact (Rat.mul_eq_zero.mp z').elim n n
    have e : (x-2)*(B:Rat)^2=0 := by grind
    have f := (Rat.mul_eq_zero.mp e).resolve_right zn
    exact neq (by grind)
  have H₁ := coordinate_minus neq Bp xd yd ci
  have ci' : (-y).num^2=x.num*(x.num+2*(B:Int)^2)*(x.num+6*(B:Int)^2) := by
    rw [← ci,Rat.neg_num]
    simp only [Int.pow_succ,Int.pow_zero,Int.one_mul,Int.neg_mul_neg]
  have H₂ := coordinate_minus (y := -y) neq Bp xd (by simpa only [Rat.neg_den] using yd) ci'
  have pn : ChordCancellation.plus x.num (-y).num B =
      ChordCancellation.minus x.num y.num B := by
    rw [Rat.neg_num]
    unfold ChordCancellation.plus ChordCancellation.minus
    grind only
  rw [H₁,H₂,pn,height_divInt (Int.pow_ne_zero dn),height_divInt (Int.pow_ne_zero dn)]
  have base : ChordCancellation.size x.num ((B:Int)^2)=H x := by
    unfold ChordCancellation.size H
    rw [Int.natAbs_pow,Int.natAbs_natCast,xd,Nat.pow_two]
  have cp' : Int.gcd x.num B=1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast]
    exact cp
  have nne : x.num≠2*(B:Int)^2 := by intro h; apply dn; unfold ChordCancellation.delta; omega
  have third := ChordCancellation.upper_reduced_pair cp' ci nne
  rwa [base] at third

theorem one_chord_short {x y : Rat} (curve : y^2=E x) (neq : x≠2) :
    H (minusAbscissa x y)≤14*H x ∨ H (minusAbscissa x (-y))≤14*H x := by
  have pair := chord_pair_heights curve neq
  by_cases a : H (minusAbscissa x y)≤14*H x
  · exact Or.inl a
  · right
    apply Nat.le_of_not_gt
    intro b
    have e := Nat.mul_lt_mul_of_le_of_lt
      (show 14*H x ≤ H (minusAbscissa x y) by omega) b
      (H_pos (minusAbscissa x y))
    rw [show (14*H x)*(14*H x)=196*(H x)^2 by grind] at e
    omega

end StrongRudin.Quartet.Pilot0124.InverseHeight

#print axioms StrongRudin.Quartet.Pilot0124.InverseHeight.chord_pair_heights
#print axioms StrongRudin.Quartet.Pilot0124.InverseHeight.one_chord_short

namespace StrongRudin.Quartet.Pilot0124.InverseHeight

open TorsionReduction

/-- Core Bézout witness, the same integer reduction used internally
by HeightTelescope. Needed for the non-rounded fourth-power bound. -/
private theorem natBezout : ∀ n a : Nat,
    ∃ b c : Int, b*(a:Int)+c*(n:Int)=(Nat.gcd a n:Int) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n recurse =>
      intro a
      by_cases h : n=0
      · subst n
        exact ⟨1,0,by simp⟩
      · have hn : 0<n := by omega
        obtain ⟨b,c,H⟩ := recurse (a%n) (Nat.mod_lt a hn) n
        refine ⟨c,b-c*(a/n:Nat),?_⟩
        have E := congrArg (fun u : Nat => (u:Int)) (Nat.mod_add_div a n)
        simp only [Int.natCast_add,Int.natCast_mul] at E
        rw [Nat.gcd_comm a n,Nat.gcd_rec n a,Nat.gcd_comm (a%n) n,← H]
        grind

private theorem signed_primitive (x z : Int) (g : Int.gcd x z=1) :
    ∃ u v : Int, u*x+v*z=1 := by
  obtain ⟨a,b,h⟩ := natBezout z.natAbs x.natAbs
  rw [←Int.gcd_eq_natAbs_gcd_natAbs,g] at h
  have e1 := Int.natAbs_eq x
  have e2 := Int.natAbs_eq z
  rcases e1 with e1|e1 <;> rcases e2 with e2|e2
  · exact ⟨a,b,by rw [e1,e2]; exact h⟩
  · exact ⟨a,-b,by rw [e1,e2]; grind⟩
  · exact ⟨-a,b,by rw [e1,e2]; grind⟩
  · exact ⟨-a,-b,by rw [e1,e2]; grind⟩


def TangentLift (x y R S : Rat) : Prop :=
  y≠0 ∧ y^2=E x ∧ ∃ m : Rat, (2*y)*m=3*x^2+16*x+12 ∧
    R=m^2-8-2*x ∧ S=m*(x-R)-y

theorem doubleChart_lift {R S : Rat} (h : DoubleChart R S) :
    ∃ x y, TangentLift x y R S := by
  obtain ⟨x,y,m,n,on,line,rx,ry⟩ := h
  exact ⟨x,y,n,on,m,line,rx,ry⟩

private theorem ratSquareNe {r : Rat} (h : r≠0) : r^2≠0 := by
  rw [show r^2=r*r by grind]
  exact fun e => (Rat.mul_eq_zero.mp e).elim h h

private theorem doubling_coordinates {x y R S : Rat} (chart : TangentLift x y R S) :
    DuplicationGcd.bot x.num x.den≠0 ∧
    R=Rat.divInt (DuplicationGcd.top x.num x.den) (DuplicationGcd.bot x.num x.den) := by
  obtain ⟨yn,on,m,line,hR,_⟩ := chart
  let a := x.num
  let b : Int := x.den
  let z : Rat := (b:Rat)
  let A := DuplicationGcd.top a b
  let B := DuplicationGcd.bot a b
  have zn : z≠0 := by
    apply intCast_ne
    have n := x.den_nz
    dsimp [b]
    omega
  have sc : x*z=(a:Rat) := by
    have e : x*(x.den:Rat)^1=(x.num:Rat) := canonical_scale x (dd := by simp)
    simpa only [a,z,b,Rat.intCast_natCast,Rat.pow_one] using e
  have T : (A:Rat)=(x^2-12)^2*z^4 := by
    unfold A DuplicationGcd.top
    simp only [Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat]
    change ((a:Rat)*(a:Rat)-12*z*z)^2=_
    rw [← sc]
    grind only
  have L : (B:Rat)=(2*y)^2*z^4 := by
    calc
      _=4*E x*z^4 := by
        unfold B DuplicationGcd.bot
        simp only [Rat.intCast_mul,Rat.intCast_add,Rat.intCast_ofNat]
        change 4*(a:Rat)*z*((a:Rat)+2*z)*((a:Rat)+6*z)=_
        rw [← sc]
        unfold E
        grind only
      _=_ := by rw [← on]; grind only
  have nz : B≠0 := by
    intro zz
    rw [zz,Rat.intCast_zero] at L
    have t : (2:Rat)*y≠0 := fun e => (Rat.mul_eq_zero.mp e).elim (by decide) yn
    have p : z^4≠0 := by
      have w := ratSquareNe zn
      rw [show z^4=(z^2)^2 by grind only]
      exact ratSquareNe w
    exact (Rat.mul_eq_zero.mp L.symm).elim (ratSquareNe t) p
  have tangent := LocalDescent.tangent_square x y m R on line hR
  have cross : R*(B:Rat)=(A:Rat) := by
    rw [L,T]
    calc
      _ = ((2*y)^2*R)*z^4 := by rw [← Rat.mul_assoc,Rat.mul_comm R ((2*y)^2)]
      _ = _ := congrArg (fun w : Rat => w*z^4) tangent
  exact ⟨nz,rational_of_cross nz cross⟩

theorem half_fourth_bound {x y R S : Rat} (chart : TangentLift x y R S) :
    (H x)^4≤2^22*H R := by
  obtain ⟨nz,rep⟩ := doubling_coordinates chart
  have prim : Int.gcd x.num (x.den:Int)=1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast]
    exact x.reduced
  obtain ⟨u,v,w⟩ := signed_primitive x.num x.den prim
  have raw := (DuplicationGcd.duplication_reduced_size w).1
  rw [rep,height_divInt nz]
  change (H x)^4≤2^22*ChordCancellation.reducedSize
    (DuplicationGcd.top x.num x.den) (DuplicationGcd.bot x.num x.den)
  simpa only [H,ChordCancellation.reducedSize,ChordCancellation.size,
    DuplicationGcd.reducedSize,Int.natAbs_natCast] using raw

end StrongRudin.Quartet.Pilot0124.InverseHeight

#print axioms StrongRudin.Quartet.Pilot0124.InverseHeight.half_fourth_bound

namespace StrongRudin.Quartet.Pilot0124.InverseHeight

open TorsionReduction LocalDescent

/-- One step uses 2-torsion, optionally negates and subtracts T, then halves. -/
def InverseChart (x y u v : Rat) : Prop :=
  ∃ X Y, TorsionShift x y X Y ∧ Y^2=E X ∧
  (TangentLift u v X Y ∨
    ∃ W R S, (W=Y ∨ W= -Y) ∧ MinusTChart X W R S ∧ TangentLift u v R S)

def budget : Nat := 2^22*252

private theorem minus_t_lift {X W r s t : Rat}
    (curve : W^2=E X) (base : X≠2) (rn : r≠0) (sn : s≠0) (tn : t≠0)
    (nearT : X=2*r^2 ∧ X+2=s^2 ∧ X+6=2*t^2) :
    ∃ S, MinusTChart X W (minusAbscissa X W) S ∧
      DoubleChart (minusAbscissa X W) S := by
  let p : Rat := s/2
  let q : Rat := t/2
  have pp : p*2=s := Rat.div_mul_cancel (by decide)
  have qq : q*2=t := Rat.div_mul_cancel (by decide)
  have pn : p≠0 := by
    intro h
    rw [h,Rat.zero_mul] at pp
    exact sn pp.symm
  have qn : q≠0 := by
    intro h
    rw [h,Rat.zero_mul] at qq
    exact tn qq.symm
  have h₁ : X+2=4*p^2 := by rw [nearT.2.1,← pp]; grind
  have h₂ : X+6=8*q^2 := by rw [nearT.2.2,← qq]; grind
  let m := (W+8)/(X-2)
  let R := m^2-10-X
  let S := -(m*(R-2)-8)
  change ∃ S, MinusTChart X W R S ∧ DoubleChart R S
  have half := signed_quartet_half X W r p q base curve nearT.1 h₁ h₂ rn pn qn
  refine ⟨S,⟨m,base,Rat.div_mul_cancel (by intro z; apply base; grind),rfl,?_⟩,half⟩
  dsimp [S]
  grind

theorem bounded_inverse_step {x y : Rat} (on : y^2=E x) (yn : y≠0)
    (large : 1019≤H x) :
    ∃ u v, InverseChart x y u v ∧ v^2=E u ∧ v≠0 ∧ (H u)^4≤budget*H x := by
  obtain ⟨X,Y,move,curve,r,s,t,rn,sn,tn,unit|nearT⟩ :=
    reduce_eight_classes x y on (fun z => yn (Rat.num_eq_zero.mp z))
  · obtain ⟨u,v,lift⟩ := doubleChart_lift (half_unit_class curve unit.1 unit.2.1 unit.2.2)
    have Ht : H X≤252*H x := Nat.le_trans (torsion_height on move).1
      (Nat.mul_le_mul_right (H x) (by decide : 18≤252))
    exact ⟨u,v,⟨X,Y,move,curve,Or.inl lift⟩,lift.2.1,lift.1,
      Nat.le_trans (half_fourth_bound lift) (by
        unfold budget; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left (2^22) Ht)⟩
  · have ht := torsion_height on move
    have base : X≠2 := by
      intro two
      rw [two,show H (2 : Rat)=2 by decide +kernel] at ht
      omega
    have short (W : Rat) (sign : W=Y ∨ W= -Y) (onW : W^2=E X)
        (small : H (minusAbscissa X W) ≤ 14*H X) :
        ∃ u v, InverseChart x y u v ∧ v^2=E u ∧ v≠0 ∧ (H u)^4≤budget*H x := by
      obtain ⟨S,sec,double⟩ := minus_t_lift onW base rn sn tn nearT
      obtain ⟨u,v,lift⟩ := doubleChart_lift double
      have Ht : H (minusAbscissa X W)≤252*H x := by
        have l := Nat.le_trans small (Nat.mul_le_mul_left 14 ht.1)
        rw [← Nat.mul_assoc] at l
        exact l
      exact ⟨u,v,⟨X,Y,move,curve,Or.inr ⟨W,_,S,sign,sec,lift⟩⟩,lift.2.1,lift.1,
        Nat.le_trans (half_fourth_bound lift) (by
          unfold budget; rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left (2^22) Ht)⟩
    rcases one_chord_short curve base with small|small
    · exact short Y (Or.inl rfl) curve small
    · have negOn : (-Y)^2=E X := by
        calc
          _ = Y^2 := by grind
          _ = _ := curve
      exact short (-Y) (Or.inr rfl) negOn small

theorem strict_inverse_step {x y : Rat} (on : y^2=E x) (yn : y≠0)
    (large : 1019≤H x) :
    ∃ u v, InverseChart x y u v ∧ v^2=E u ∧ v≠0 ∧ H u<H x := by
  obtain ⟨u,v,step,curve,vn,cost⟩ := bounded_inverse_step on yn large
  refine ⟨u,v,step,curve,vn,?_⟩
  have b : budget < (H x)^3 := Nat.lt_of_lt_of_le
    (by decide +kernel : budget < 1019^3) (Nat.pow_le_pow_left large 3)
  have c := Nat.mul_lt_mul_of_pos_right b (H_pos x)
  rw [← Nat.pow_succ] at c
  apply Nat.lt_of_not_ge
  intro h
  exact Nat.not_lt_of_ge (Nat.le_trans (Nat.pow_le_pow_left h 4) cost) c

/-- This relation records the actual rational charts, not a group
structure or an assertion about an odd-multiple class. -/
inductive DescentPath : Rat → Rat → Rat → Rat → Prop
  | refl (x y : Rat) : DescentPath x y x y
  | step {x y u v a b : Rat} : InverseChart x y u v →
      DescentPath u v a b → DescentPath x y a b

theorem descent_to_terminal {x y : Rat} (on : y^2=E x) (yn : y≠0) :
    ∃ u v, DescentPath x y u v ∧ v^2=E u ∧ v≠0 ∧ H u≤1018 := by
  have go (N : Nat) : ∀ x y : Rat, H x=N → y^2=E x → y≠0 →
      ∃ u v, DescentPath x y u v ∧ v^2=E u ∧ v≠0 ∧ H u≤1018 := by
    induction N using Nat.strongRecOn with
    | ind N ih =>
      intro x y h on yn
      by_cases b : N≤1018
      · exact ⟨x,y,DescentPath.refl x y,on,yn,by omega⟩
      · obtain ⟨u,v,step,on',vn,lt⟩ := strict_inverse_step on yn (by omega)
        obtain ⟨a,b,p,on'',bn,s⟩ := ih (H u) (by omega) u v rfl on' vn
        exact ⟨a,b,DescentPath.step step p,on'',bn,s⟩
  exact go (H x) x y rfl on yn

/-- Every terminal point lies in the following explicit primitive
integer window, which does not assert that any finite search has run. -/
theorem terminal_integer_window {u v : Rat} (on : v^2=E u) (small : H u≤1018) :
    ∃ B : Nat, 0<B ∧ B≤31 ∧ u.num.natAbs≤1018 ∧
      u.den=B*B ∧ v.den=B^3 ∧ Nat.gcd u.num.natAbs B=1 ∧
      v.num*v.num=u.num*(u.num+2*(B:Int)*(B:Int))*(u.num+6*(B:Int)*(B:Int)) := by
  obtain ⟨B,pos,den,denY,prim,curve⟩ := AffineSupport.denominator_chart u v on
  have D := Nat.le_trans (Nat.le_max_right u.num.natAbs u.den) small
  have A := Nat.le_trans (Nat.le_max_left u.num.natAbs u.den) small
  rw [den] at D
  have Bsmall : B≤31 := by
    by_cases h : B≤31
    · exact h
    · have bs : 32≤B := by omega
      have m : 32*32≤B*B := Nat.mul_le_mul bs bs
      omega
  refine ⟨B,pos,Bsmall,A,den,denY,prim,?_⟩
  grind only

end StrongRudin.Quartet.Pilot0124.InverseHeight

#print axioms StrongRudin.Quartet.Pilot0124.InverseHeight.bounded_inverse_step
#print axioms StrongRudin.Quartet.Pilot0124.InverseHeight.strict_inverse_step
#print axioms StrongRudin.Quartet.Pilot0124.InverseHeight.descent_to_terminal
#print axioms StrongRudin.Quartet.Pilot0124.InverseHeight.terminal_integer_window