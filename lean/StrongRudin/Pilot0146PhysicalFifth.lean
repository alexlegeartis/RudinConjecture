import StrongRudin.Pilot0146PhysicalThird

/-! Exact index five on the 0146 chart, and its physical record
obstruction. The result does not assert an all-multiples curve law. -/
namespace StrongRudin.Quartet.Pilot0146.Fifth

open StrongRudin.ThirdShortModel StrongRudin.ThirdEarlyRecords

def dup (u v : Int) (a : Int×Int) : Int×Int :=
  ((a.1^2-u*v*a.2^2)^2,4*a.1*a.2*(a.1+u*a.2)*(a.1+v*a.2))

def next (b u v : Int) (a c : Int×Int) : Int×Int :=
  ((a.1*c.1-u*v*a.2*c.2)^2,b*(a.1*c.2-c.1*a.2)^2)

def value (b u v : Int) (n : Nat) : Int×Int :=
  if n≤1 then (b,1)
  else if n%2=0 then dup u v (value b u v (n/2))
  else next b u v (value b u v (n/2)) (value b u v (n/2+1))
termination_by n
decreasing_by all_goals omega

/-- Indices two and three are the adjacent arguments of the actual
homogeneous step. No division or reduction is performed. -/
def pair : Int×Int := next 4 2 20 (dup 2 20 (4,1)) (ThirdSlope.third 1 4 6)

theorem exact_value : value 4 2 20 5=pair := by decide +kernel

theorem fixture :
    pair.1-4*pair.2=40893439919439734636544*(-120120) ∧
    24*pair.2=40893439919439734636544*797449 := by decide +kernel

theorem rational_fixture :
    (pair.1:Rat)=(306916/797449)*(pair.2:Rat) ∧ pair.2≠0 := by decide +kernel


/-- Independent rational tangent and secant calculation for the three
specific points (no group-law transport and no law for general m). -/
theorem rational_tangent_and_chords :
    let s₂ : Rat := (3*4^2+2*22*4+40)/(2*24)
    let x₂ := s₂^2-22-4-4
    let y₂ := -(24+s₂*(x₂-4))
    let s₃ := (y₂-24)/(x₂-4)
    let x₃ := s₃^2-22-x₂-4
    let y₃ := -(y₂+s₃*(x₃-x₂))
    let s₅ := (y₂-y₃)/(x₂-x₃)
    let x₅ := s₅^2-22-x₂-x₃
    x₂≠4 ∧ x₂≠x₃ ∧
    x₂=1/4 ∧ y₂= -27/8 ∧ x₃=676/25 ∧ y₃= -24024/125 ∧
    x₅=306916/797449 ∧ (pair.1:Rat)=x₅*(pair.2:Rat) := by decide +kernel

/-- Literal homogeneous slope, including the orientation. -/
theorem signed_slope {A S : Int}
    (h : A*(pair.1-4*pair.2)=(24*pair.2)*S) :
    (-120120)*A=797449*S := by
  rw [fixture.1,fixture.2] at h
  omega

/-- The fifth abscissa selects the reflected orientation. For any
positive dilation, the *physical* step must divide 120120. -/
theorem physical_fifth_step {A q e g : Int} (hA : 0<A) (hq : 0<q) (hg : 0<g)
    (sign : e=1 ∨ e= -1) (co : Int.gcd A q=1)
    (h : A*(pair.1-4*pair.2)=(24*pair.2)*(e*q*g)) :
    e= -1 ∧ (q∣120120) ∧ 120120*A=797449*(q*g) := by
  have H := signed_slope h
  have ep : e= -1 := by
    rcases sign with he|he
    · have qp := Int.mul_pos hq hg
      rw [he,Int.one_mul] at H
      omega
    · exact he
  rw [ep,Int.neg_one_mul,Int.neg_mul] at H

  have HH : 120120*A=797449*(q*g) := by
    have G := congrArg (fun n : Int => -n) H
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using G
  refine ⟨ep,?_,HH⟩
  have dp : q∣A*120120 := by
    refine ⟨797449*g,?_⟩
    have e0 : A*120120=120120*A := by grind
    have e1 : 797449*(q*g)=q*(797449*g) := by grind
    exact e0.trans (HH.trans e1)
  have dc := (Int.dvd_gcd_mul_iff_dvd_mul (k:=q) (n:=A) (m:=120120)).mpr dp
  rwa [Int.gcd_comm q A,co,Int.ofNat_one,Int.one_mul] at dc

theorem scale_one_parameters {A q e : Int} (hA : 0<A) (hq : 0<q)
    (sign : e=1 ∨ e= -1) (co : Int.gcd A q=1)
    (h : A*(pair.1-4*pair.2)=(24*pair.2)*(e*q)) :
    A=797449 ∧ q=120120 ∧ e= -1 := by
  have H : A*(pair.1-4*pair.2)=(24*pair.2)*(e*q*1) := by
    simpa only [Int.mul_one] using h
  obtain ⟨e1,_,eq⟩ := physical_fifth_step hA hq (by decide : (0:Int)<1) sign co H
  rw [Int.mul_one] at eq
  have d : (797449:Int)∣120120*A := ⟨q,eq⟩
  have d' := (Int.dvd_gcd_mul_iff_dvd_mul (k:=797449) (n:=120120) (m:=A)).mpr d
  rw [show Int.gcd 797449 120120=1 by decide,Int.ofNat_one,Int.one_mul] at d'
  obtain ⟨r,hr⟩ := d'
  have eQ : q=120120*r := by
    apply Int.eq_of_mul_eq_mul_left (a:=797449) (by decide)
    rw [hr] at eq
    calc
      797449*q = 120120*(797449*r) := eq.symm
      _ = 797449*(120120*r) := by ac_rfl
  rw [hr,eQ,Int.gcd_mul_right,show Int.gcd 797449 120120=1 by decide,Nat.one_mul] at co
  have rp : 0≤r := by
    rw [hr] at hA
    by_cases h : 0≤r
    · exact h
    · have nh := Int.mul_nonpos_of_nonneg_of_nonpos (by decide : (0:Int)≤797449)
        (show r≤0 by omega)
      omega
  have r1 : r=1 := by
    rw [← Int.natAbs_of_nonneg rp,co]
    rfl
  rw [r1,Int.mul_one] at hr eQ
  exact ⟨hr,eQ,e1⟩

/-- This is a genuine reflected quartet in a positive progression. -/
theorem live_quartet :
    (797449:Int)=893^2 ∧ 797449-120120=823^2 ∧
    797449-4*120120=563^2 ∧ 797449-6*120120=277^2 ∧
    Int.gcd 797449 120120=1 ∧
    797449*(pair.1-4*pair.2)=(24*pair.2)*(-120120) := by decide +kernel

/-- In the positive orientation from its left endpoint, this real orbit
has hits at 0,2,5,6 and 115, with no fifth before 115. -/
theorem first_five_positive :
    (List.range 116).filter (fun (j:Nat)=>square (76729+120120*(j:Int)))=[0,2,5,6,115] := by
  decide +kernel

/-- Small direct control on both possible width-seven intervals,
stored at indices m+1. -/
theorem width_seven :
    (List.range 9).filter (fun (i:Nat)=>square (797449-120120*((i:Int)-1)))=[1,2,5,7] := by
  decide +kernel

theorem no_scale_one_fifth {A q e m r : Int} (hA : 0<A) (hq : 0<q)
    (sign : e=1 ∨ e= -1) (co : Int.gcd A q=1)
    (h : A*(pair.1-4*pair.2)=(24*pair.2)*(e*q))
    (lo : -1≤m) (hi : m≤7)
    (fresh : m≠0 ∧ m≠1 ∧ m≠4 ∧ m≠6)
    (hit : r^2=A+e*q*m) : False := by
  obtain ⟨a0,q0,e0⟩ := scale_one_parameters hA hq sign co h
  rw [a0,q0,e0,Int.neg_one_mul] at hit
  let i := (m+1).toNat
  have ic : (i:Int)=m+1 := Int.toNat_of_nonneg (by omega)
  have hi9 : i<9 := by omega
  have hh : square (797449-120120*((i:Int)-1))=true := by
    apply square_of_int_root (r:=r)
    rw [ic]
    omega
  have inside : i∈(List.range 9).filter (fun (i:Nat)=>square (797449-120120*((i:Int)-1))) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hi9,hh⟩
  rw [width_seven] at inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  omega


section Actual

variable {K : Nat} (D : IntSource K) (P : NormalizedAt D.n)

/-- Single projective comparison against the actual rational hit. -/
def SameX : Prop := (pair.1:Rat)=Pilot0146.hitX D P*(pair.2:Rat)

theorem actual_signed_slope (key : (P.b,P.c,P.d)=(1,4,6)) (h : SameX D P) :
    D.pivotSq P*(pair.1-4*pair.2)=(24*pair.2)*(P.e*D.stepZ*P.g) := by
  apply Rat.intCast_inj.mp
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat]
  unfold SameX at h
  rw [h]
  have s := (Pilot0146.curve_and_signed_slope D P key).2
  simp only [Rat.intCast_mul] at s
  grind

theorem actual_physical_divisor (key : (P.b,P.c,P.d)=(1,4,6)) (h : SameX D P) :
    P.e= -1 ∧ (D.stepZ∣120120) ∧ 120120*D.pivotSq P=797449*(D.stepZ*P.g) := by
  have qp : 0<D.stepZ := by have := D.positive; unfold IntSource.stepZ; omega
  have gp : 0<(P.g:Int) := by have := P.scale; omega
  exact physical_fifth_step (D.pivot_pos P) qp gp P.sign (D.pivot_gcd P)
    (actual_signed_slope D P key h)

private theorem index_eq_of_pos_eq {i j : Fin K} (eq : D.n i=D.n j) :
    i=j := by
  by_cases e : i=j
  · exact e
  · have sub : i.val<j.val ∨ j.val<i.val := by omega
    rcases sub with s|s
    · have z := D.inc i j s
      omega
    · have z := D.inc j i s
      omega

/-- Same physical 0146 quartet and same actual fifth root in the interval.
The interval forces g=1; forward orientation is impossible already by
the signed slope, and the reflected orbit has no fifth in this span. -/
theorem no_actual_fifth_in_width_seven {l u : Int} {f : Fin K}
    (key : (P.b,P.c,P.d)=(1,4,6)) (h : SameX D P) (span : u-l≤7)
    (pivot : l≤(D.n P.pivot:Int) ∧ (D.n P.pivot:Int)≤u)
    (last : l≤(D.n P.endpoint:Int) ∧ (D.n P.endpoint:Int)≤u)
    (extra : l≤(D.n f:Int) ∧ (D.n f:Int)≤u)
    (new : f≠P.pivot ∧ f≠P.slotB ∧ f≠P.slotC ∧ f≠P.endpoint) :
    False := by
  have ep := (actual_physical_divisor D P key h).1
  have e1 : P.b=1 := congrArg Prod.fst key
  have e4 : P.c=4 := congrArg (fun k => k.2.1) key
  have e6 : P.d=6 := congrArg (fun k => k.2.2) key
  have far := P.endpoint_eq
  rw [ep,e6] at far
  have gs := P.scale
  have g1 : P.g=1 := by omega
  rw [g1] at far
  have s1 := P.slotB_eq
  have s4 := P.slotC_eq
  rw [ep,e1,g1] at s1
  rw [ep,e4,g1] at s4
  let m := (D.n P.pivot:Int)-(D.n f:Int)
  have mlo : -1≤m := by dsimp [m]; omega
  have mhi : m≤7 := by dsimp [m]; omega
  have fresh : m≠0 ∧ m≠1 ∧ m≠4 ∧ m≠6 := by
    refine ⟨fun h0 => new.1 (index_eq_of_pos_eq D ?_),
      fun h1 => new.2.1 (index_eq_of_pos_eq D ?_),
      fun h4 => new.2.2.1 (index_eq_of_pos_eq D ?_),
      fun h6 => new.2.2.2 (index_eq_of_pos_eq D ?_)⟩ <;> dsimp [m] at * <;> omega
  have z1 := actual_signed_slope D P key h
  rw [g1] at z1
  have slope : D.pivotSq P*(pair.1-4*pair.2)=(24*pair.2)*(P.e*D.stepZ) := by
    simpa only [Int.ofNat_one,Int.mul_one] using z1
  have hit : (D.x f)^2=D.pivotSq P+P.e*D.stepZ*m := by
    unfold IntSource.pivotSq
    rw [D.hit f,D.hit P.pivot,ep]
    dsimp only [m]
    change D.a+D.stepZ*(D.n f:Int) =
      D.a+D.stepZ*(D.n P.pivot:Int)+(-1)*D.stepZ*((D.n P.pivot:Int)-(D.n f:Int))
    grind
  have qp : 0<D.stepZ := by have := D.positive; unfold IntSource.stepZ; omega
  exact no_scale_one_fifth (D.pivot_pos P) qp P.sign (D.pivot_gcd P)
    slope mlo mhi fresh hit

end Actual

end StrongRudin.Quartet.Pilot0146.Fifth

#print axioms StrongRudin.Quartet.Pilot0146.Fifth.exact_value
#print axioms StrongRudin.Quartet.Pilot0146.Fifth.physical_fifth_step
#print axioms StrongRudin.Quartet.Pilot0146.Fifth.scale_one_parameters
#print axioms StrongRudin.Quartet.Pilot0146.Fifth.live_quartet
#print axioms StrongRudin.Quartet.Pilot0146.Fifth.first_five_positive
#print axioms StrongRudin.Quartet.Pilot0146.Fifth.no_scale_one_fifth

#print axioms StrongRudin.Quartet.Pilot0146.Fifth.actual_physical_divisor
#print axioms StrongRudin.Quartet.Pilot0146.Fifth.no_actual_fifth_in_width_seven

#print axioms StrongRudin.Quartet.Pilot0146.Fifth.rational_tangent_and_chords
