import StrongRudin.ThirdCertificateGuard
import StrongRudin.Pilot0124LocalDescent

/-! The 0124 point and one exact halving step use the original four
Fin-root witnesses. No independent rational point is chosen. -/
namespace StrongRudin.ThirdShortModel.Pilot0124ActualHalf

open ThirdEarlyRecords StrongRudin.Quartet.Pilot0124

variable {K : Nat}

private theorem original_root_ne (D : IntSource K) (i : Fin K) : D.x i≠0 := by
  intro z
  have cop : Int.gcd ((D.x i)^2) D.stepZ=1 := by
    rw [D.hit i,Int.gcd_add_mul_left_left]
    exact D.primitive
  rw [z,Int.zero_pow (by decide : (2:Nat)≠0),Int.gcd_zero_left] at cop
  change 4*D.Q=1 at cop
  have p := D.positive
  omega

private theorem cast_root_ne {x : Int} (nz : x≠0) : (x:Rat)≠0 := by
  intro h
  apply nz
  apply Rat.intCast_inj.mp
  rw [Rat.intCast_zero]
  exact h

private theorem square_ne {x : Rat} (nz : x≠0) : x^2≠0 := by
  rw [show x^2=x*x by grind]
  intro h
  exact (Rat.mul_eq_zero.mp h).elim nz nz

private theorem div_ne {x z : Rat} (nx : x≠0) (nz : z≠0) : x/z≠0 := by
  intro t
  have e : (x/z)*z=x := Rat.div_mul_cancel nz
  rw [t,Rat.zero_mul] at e
  exact nx e.symm

def ratioEnd (D : IntSource K) (P : NormalizedAt D.n) : Rat :=
  (D.x P.endpoint:Rat)/(D.x P.pivot:Rat)

def ratioMid (D : IntSource K) (P : NormalizedAt D.n) : Rat :=
  (D.x P.slotC:Rat)/(D.x P.pivot:Rat)

def ratioFirst (D : IntSource K) (P : NormalizedAt D.n) : Rat :=
  (D.x P.slotB:Rat)/(D.x P.pivot:Rat)

def xPhys (D : IntSource K) (P : NormalizedAt D.n) : Rat := 2*(ratioEnd D P)^2
def yPhys (D : IntSource K) (P : NormalizedAt D.n) : Rat :=
  8*ratioEnd D P*ratioMid D P*ratioFirst D P

structure Data (D : IntSource K) (P : NormalizedAt D.n) : Prop where
  end_ne : ratioEnd D P≠0
  mid_ne : ratioMid D P≠0
  first_ne : ratioFirst D P≠0
  x_nonT : xPhys D P≠2
  y_nonzero : yPhys D P≠0
  curve : (yPhys D P)^2=(xPhys D P)*(xPhys D P+2)*(xPhys D P+6)
  mid_sq : xPhys D P+2=4*(ratioMid D P)^2
  first_sq : xPhys D P+6=8*(ratioFirst D P)^2
  projective : (xPhys D P)*(D.pivotSq P:Rat)=(D.hitNumerator P:Rat)

theorem data (D : IntSource K) (P : NormalizedAt D.n)
    (b : P.b=1) (c : P.c=2) (d : P.d=4) : Data D P := by
  let x0 : Rat := D.x P.pivot
  let x₁ : Rat := D.x P.slotB
  let x₂ : Rat := D.x P.slotC
  let x₄ : Rat := D.x P.endpoint
  let r := ratioEnd D P
  let s := ratioMid D P
  let t := ratioFirst D P
  let X := xPhys D P
  let Y := yPhys D P
  have n0 : x0≠0 := cast_root_ne (original_root_ne D P.pivot)
  have e0 : r*x0=x₄ := Rat.div_mul_cancel n0
  have e2 : s*x0=x₂ := Rat.div_mul_cancel n0
  have e1 : t*x0=x₁ := Rat.div_mul_cancel n0
  have rn : r≠0 := div_ne (cast_root_ne (original_root_ne D P.endpoint)) n0
  have sn : s≠0 := div_ne (cast_root_ne (original_root_ne D P.slotC)) n0
  have tn : t≠0 := div_ne (cast_root_ne (original_root_ne D P.slotB)) n0
  have forms := D.projective_square_flags P
  have f₂ : 2*(D.x P.endpoint)^2+2*(D.x P.pivot)^2=4*(D.x P.slotC)^2 := by
    have e := forms.2.1
    simp only [IntSource.hitNumerator,IntSource.pivotSq,b,c,d] at e
    grind
  have f₁ : 2*(D.x P.endpoint)^2+6*(D.x P.pivot)^2=8*(D.x P.slotB)^2 := by
    have e := forms.2.2
    simp only [IntSource.hitNumerator,IntSource.pivotSq,b,c,d] at e
    grind
  have a₂ : 2*x₄^2+2*x0^2=4*x₂^2 := by
    have e := congrArg (fun z : Int => (z:Rat)) f₂
    simpa only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat] using e
  have a₁ : 2*x₄^2+6*x0^2=8*x₁^2 := by
    have e := congrArg (fun z : Int => (z:Rat)) f₁
    simpa only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow,Rat.intCast_ofNat] using e
  have EqX : X=2*r^2 := rfl
  have EqY : Y=8*r*s*t := rfl
  have h₂ : X+2=4*s^2 := by
    have mul : (X+2-4*s^2)*x0^2=0 := by grind
    have z := (Rat.mul_eq_zero.mp mul).resolve_right (square_ne n0)
    grind
  have h₁ : X+6=8*t^2 := by
    have mul : (X+6-8*t^2)*x0^2=0 := by grind
    have z := (Rat.mul_eq_zero.mp mul).resolve_right (square_ne n0)
    grind
  have notT : X≠2 := by
    intro same
    have eq : x₄^2=x0^2 := by grind
    have intEq := Rat.intCast_inj.mp
      (show (((D.x P.endpoint)^2:Int):Rat)=(((D.x P.pivot)^2:Int):Rat) from by
        rw [Rat.intCast_pow,Rat.intCast_pow]
        exact eq)
    rw [D.hit P.endpoint,D.hit P.pivot,P.endpoint_eq,d] at intEq
    have qpos : (0:Int)<D.stepZ := by
      have := D.positive
      change (0:Int)<((4*D.Q:Nat):Int)
      omega
    have sc : (0:Int)<P.g := by have := P.scale; omega
    have z : (D.stepZ*P.e)*(P.g:Int)=0 := by grind
    have qi : D.stepZ≠0 := Int.ne_of_gt qpos
    have si : (P.g:Int)≠0 := Int.ne_of_gt sc
    have ei : P.e≠0 := by rcases P.sign with e|e <;> rw [e] <;> decide
    exact (Int.mul_ne_zero (Int.mul_ne_zero qi ei) si) z
  have nonY : Y≠0 := by
    rw [EqY]
    exact fun h => (Rat.mul_eq_zero.mp h).elim
      (fun h' => (Rat.mul_eq_zero.mp h').elim
        (fun h'' => (Rat.mul_eq_zero.mp h'').elim (by decide) rn) sn) tn
  have curve : Y^2=X*(X+2)*(X+6) := by rw [EqY,h₂,h₁,EqX]; grind
  have phys : X*(D.pivotSq P:Rat)=(D.hitNumerator P:Rat) := by
    simp only [IntSource.pivotSq,IntSource.hitNumerator,b,c,Rat.intCast_pow,Rat.intCast_mul,Rat.intCast_natCast,Rat.natCast_ofNat,Rat.one_mul]
    change X*x0^2=2*x₄^2
    grind
  exact ⟨rn,sn,tn,notT,nonY,curve,h₂,h₁,phys⟩

/-- A genuine actual short-window point P has a rational coordinate
half after subtracting T. The tangent and both coordinates are
literal identities; an abstract group API is not needed to verify them. -/
theorem same_root_half (D : IntSource K) (P : NormalizedAt D.n)
    (b : P.b=1) (c : P.c=2) (d : P.d=4) :
    let X := xPhys D P
    let Y := yPhys D P
    let m := (Y+8)/(X-2)
    let R := m^2-10-X
    let S := -(m*(R-2)-8)
    ∃ qx qy lam : Rat, qy≠0 ∧ qy^2=qx*(qx+2)*(qx+6) ∧
      (2*qy)*lam=3*qx^2+16*qx+12 ∧
      R=lam^2-8-2*qx ∧ S=lam*(qx-R)-qy := by
  have H := data D P b c d
  exact LocalDescent.signed_quartet_half (xPhys D P) (yPhys D P)
    (ratioEnd D P) (ratioMid D P) (ratioFirst D P)
    H.x_nonT H.curve rfl H.mid_sq H.first_sq H.end_ne H.mid_ne H.first_ne

end StrongRudin.ThirdShortModel.Pilot0124ActualHalf

#print axioms StrongRudin.ThirdShortModel.Pilot0124ActualHalf.data
#print axioms StrongRudin.ThirdShortModel.Pilot0124ActualHalf.same_root_half
