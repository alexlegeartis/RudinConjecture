import StrongRudin.Pilot0146PhysicalFifth

/-! The actual 0236 fifth-coordinate orbit in a width-96 interval.
The square anchor, not a general point/sieve law, makes the finite
test tiny: only six physical scales are possible. -/
namespace StrongRudin.Quartet.Pilot0236.Fifth

open StrongRudin.ThirdShortModel StrongRudin.ThirdEarlyRecords

def pair : Int×Int := Pilot0146.Fifth.value 6 6 12 5

theorem fixture :
    pair.1-6*pair.2=36845653286788892983296*(-369572280) ∧
    36*pair.2=36845653286788892983296*2754885169 := by decide +kernel

theorem rational_fixture :
    (pair.1:Rat)=(3224708934/2754885169)*(pair.2:Rat) ∧ pair.2≠0 := by decide +kernel

theorem signed_slope {A S : Int}
    (h : A*(pair.1-6*pair.2)=(36*pair.2)*S) :
    (-369572280)*A=2754885169*S := by
  rw [fixture.1,fixture.2] at h
  apply Int.eq_of_mul_eq_mul_left (a:=36845653286788892983296) (by decide)
  calc
    (36845653286788892983296:Int)*((-369572280)*A) =
        A*(36845653286788892983296*(-369572280)) := by ac_rfl
    _ = (36845653286788892983296*2754885169)*S := h
    _ = 36845653286788892983296*(2754885169*S) := by ac_rfl

theorem primitive_orbit {A q e g : Int} (hA : 0<A) (hq : 0<q) (hg : 0<g)
    (sign : e=1 ∨ e= -1) (co : Int.gcd A q=1)
    (h : A*(pair.1-6*pair.2)=(36*pair.2)*(e*q*g)) :
    e= -1 ∧ (q∣369572280) ∧ 369572280*A=2754885169*(q*g) := by
  have H := signed_slope h
  have ep : e= -1 := by
    rcases sign with he|he
    · have p := Int.mul_pos
        (show (0:Int)<2754885169 by decide) (Int.mul_pos hq hg)
      have n := Int.mul_neg_of_neg_of_pos (by decide : (-369572280:Int)<0) hA
      rw [he,Int.one_mul] at H
      exact False.elim (Int.lt_asymm (H ▸ n) p)
    · exact he
  rw [ep,Int.neg_one_mul,Int.neg_mul] at H
  have E : 369572280*A=2754885169*(q*g) := by
    have z := congrArg (fun u : Int => -u) H
    simpa only [Int.neg_mul,Int.mul_neg,Int.neg_neg] using z
  refine ⟨ep,?_,E⟩
  have p : q∣A*369572280 := ⟨2754885169*g,by
    calc
      A*369572280=369572280*A := by ac_rfl
      _ = 2754885169*(q*g) := E
      _ = q*(2754885169*g) := by ac_rfl⟩
  have d := (Int.dvd_gcd_mul_iff_dvd_mul (k:=q) (n:=A) (m:=369572280)).mpr p
  rwa [Int.gcd_comm q A,co,Int.ofNat_one,Int.one_mul] at d

set_option maxHeartbeats 800000 in
/-- A square anchor forces the common rational scale to be a square.
This is the reduction absent from the plain step-divisibility bound. -/
theorem square_scaling {A r e : Int} {q g : Nat}
    (hA : 0<A) (root : r^2=A) (hq : 0<q) (hg : 0<g)
    (sign : e=1 ∨ e= -1) (co : Int.gcd A (q:Int)=1)
    (h : A*(pair.1-6*pair.2)=(36*pair.2)*(e*(q:Int)*(g:Int))) :
    ∃ (d s : Nat), e= -1 ∧ 0<d ∧ 0<s ∧ q*d=369572280 ∧
      g=d*s^2 ∧ A=2754885169*((s:Int)^2) := by
  obtain ⟨ep,di,rel⟩ := primitive_orbit hA (by omega : 0<(q:Int))
    (by omega : 0<(g:Int)) sign co h
  obtain ⟨d,dQ⟩ : (q:Nat)∣369572280 := Int.ofNat_dvd.mp di
  have dp : 0<d := by
    by_cases dh : d=0
    · simp only [dh,Nat.mul_zero] at dQ
      omega
    · omega
  have da : (2754885169:Int)∣369572280*A := ⟨(q:Int)*(g:Int),rel⟩
  have da' := (Int.dvd_gcd_mul_iff_dvd_mul (k:=2754885169) (n:=369572280) (m:=A)).mpr da
  rw [show Int.gcd 2754885169 369572280=1 by decide,Int.ofNat_one,Int.one_mul] at da'
  obtain ⟨j,aj⟩ := da'
  have jn : 0≤j := by
    by_cases j0 : 0≤j
    · exact j0
    · have p := Int.mul_nonpos_of_nonneg_of_nonpos
        (by decide : (0:Int)≤2754885169) (Int.le_of_lt (Int.not_le.mp j0))
      rw [aj] at hA
      exact False.elim ((Int.not_lt.mpr p) hA)
  have gn : r.natAbs^2=52487^2*j.toNat := by
    apply Int.ofNat_inj.mp
    simp only [Int.natCast_pow,Int.natCast_mul,Int.natAbs_pow_two,Int.toNat_of_nonneg jn]
    exact root.trans aj
  have sk : 52487∣r.natAbs := by
    apply (Nat.pow_dvd_pow_iff (by decide : (2:Nat)≠0)).mp
    exact ⟨j.toNat,gn⟩
  obtain ⟨s,rs⟩ := sk
  have js : j.toNat=s^2 := by
    rw [rs,Nat.mul_pow] at gn
    exact (Nat.eq_of_mul_eq_mul_left (by decide : (0:Nat)<52487^2) gn).symm
  have jp : j=(s:Int)^2 := by
    rw [← Int.toNat_of_nonneg jn,js,Int.natCast_pow]
  have Ar : A=2754885169*((s:Int)^2) := by rw [aj,jp]
  have sp : 0<s := Nat.pos_of_ne_zero (fun hs => by
    rw [hs] at Ar
    have az : A=0 := Ar.trans (by decide)
    rw [az] at hA
    exact Int.lt_irrefl 0 hA)
  refine ⟨d,s,ep,dp,sp,dQ.symm,?_,Ar⟩
  have eq : (q:Int)*(g:Int)=369572280*(s:Int)^2 := by
    apply Int.eq_of_mul_eq_mul_left (a:=2754885169) (by decide)
    calc
      (2754885169:Int)*((q:Int)*(g:Int))=369572280*A := rel.symm
      _ = 369572280*(2754885169*(s:Int)^2) := by rw [Ar]
      _ = 2754885169*(369572280*(s:Int)^2) := by ac_rfl
  have E : q*g=369572280*s^2 := by
    apply Int.ofNat_inj.mp
    exact eq
  rw [dQ,Nat.mul_assoc] at E
  exact Nat.eq_of_mul_eq_mul_left hq E

def keptScale (d : Nat) : Bool := [1,3,5,7,11,15].contains d

set_option maxRecDepth 100000 in
/-- The checked search space is 17 possible d and five possible s,
not a range of progression values. -/
theorem scale_check :
    ∀ d : Fin 17, ∀ s : Fin 5, 0<d.val → 0<s.val → d.val*s.val^2≤16 →
      369572280%d.val=0 → (369572280/d.val)%8=0 →
      Nat.gcd (2754885169*s.val^2) (369572280/d.val)=1 →
      s.val=1 ∧ keptScale d.val=true := by decide +kernel

/-- Actual width96 forces all anchor square scaling away, rather than
merely bounding the physical q by a large integer. -/
theorem width96_parameters {A r e : Int} {q g : Nat}
    (hA : 0<A) (root : r^2=A) (hq : 0<q) (hg : 0<g) (up : g≤16) (eight : 8∣q)
    (sign : e=1 ∨ e= -1) (co : Int.gcd A (q:Int)=1)
    (h : A*(pair.1-6*pair.2)=(36*pair.2)*(e*(q:Int)*(g:Int))) :
    e= -1 ∧ A=2754885169 ∧ q*g=369572280 ∧ keptScale g=true := by
  obtain ⟨d,s,ep,dp,sp,qD,gD,ar⟩ := square_scaling hA root hq hg sign co h
  have top : d*s^2≤16 := gD ▸ up
  have sn : 1≤s^2 := Nat.one_le_pow 2 s (by omega)
  have ds : d≤16 := Nat.le_trans (Nat.le_mul_of_pos_right d (by omega : 0<s^2)) top
  have sq16 : s^2≤16 := Nat.le_trans (Nat.le_mul_of_pos_left _ dp) top
  have ss : s<5 := by
    by_cases hs : s<5
    · exact hs
    · have z := Nat.pow_le_pow_left (show 5≤s by omega) 2
      change 25≤s^2 at z
      omega
  have eq : 369572280/d=q := by
    rw [← qD,Nat.mul_comm,Nat.mul_div_cancel_left _ dp]
  have rz : 369572280%d=0 := Nat.mod_eq_zero_of_dvd ⟨q,by rw [← qD,Nat.mul_comm]⟩
  have cop : Nat.gcd (2754885169*s^2) q=1 := by
    have castA : A=((2754885169*s^2:Nat):Int) := by
      rw [Int.natCast_mul,Int.natCast_pow]
      exact ar
    rw [castA,Int.gcd_natCast_natCast] at co
    exact co
  have e8 : (369572280/d)%8=0 := by rw [eq]; exact Nat.mod_eq_zero_of_dvd eight
  have c := scale_check ⟨d,by omega⟩ ⟨s,ss⟩ dp sp top rz e8
    (by dsimp only; rw [eq]; exact cop)
  obtain ⟨s1,D⟩ := c
  change s=1 at s1
  rw [s1,Nat.one_pow,Nat.mul_one] at gD
  refine ⟨ep,?_,?_,?_⟩
  · rw [s1,Int.ofNat_one,Int.one_pow,Int.mul_one] at ar
    exact ar
  · rw [gD]; exact qD
  · rw [gD]; exact D


set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
/-- Exact integer square support. i stores j+96; only the six proved
scales enter and each sees at most the physical width96 window. -/
theorem width96_grid :
    ∀ g : Fin 17, ∀ i : Fin 193, keptScale g.val=true →
      let j : Int := (i.val:Int)-96
      6*(g.val:Int)-96≤j → j≤96 →
      square (537451489+((369572280/g.val:Nat):Int)*j)=true →
      j=0 ∨ j=3*(g.val:Int) ∨ j=4*(g.val:Int) ∨ j=6*(g.val:Int) := by decide +kernel

theorem physical_width96_offsets {g q : Nat} {j r : Int} (g0 : 0<g) (hi : g≤16)
    (good : keptScale g=true) (prod : q*g=369572280) (lo : 6*(g:Int)-96≤j) (top : j≤96)
    (hit : r^2=537451489+(q:Int)*j) :
    j=0 ∨ j=3*(g:Int) ∨ j=4*(g:Int) ∨ j=6*(g:Int) := by
  have eq : 369572280/g=q := by
    rw [← prod,Nat.mul_comm,Nat.mul_div_cancel_left _ g0]
  let i := (j+96).toNat
  have ij : (i:Int)-96=j := by
    dsimp [i]
    rw [Int.toNat_of_nonneg (by omega)]
    omega
  have small : i<193 := by omega
  have sq : square (537451489+(q:Int)*j)=true := square_of_int_root hit
  have result := width96_grid ⟨g,by omega⟩ ⟨i,small⟩ good
  dsimp only at result
  rw [ij,eq] at result
  exact result lo top sq

/-- A genuine 5T quartet and its next genuine square; offsets are
from the left endpoint, which is not the chart's anchor. -/
theorem live_fifth_control :
    (537451489:Int)=23183^2 ∧ 537451489+3*369572280=40573^2 ∧
    537451489+4*369572280=44897^2 ∧ 537451489+6*369572280=52487^2 ∧
    537451489+493*369572280=427477^2 ∧ Int.gcd 537451489 369572280=1 ∧
    2754885169*(pair.1-6*pair.2)=(36*pair.2)*(-369572280) := by decide +kernel


/-- Independent closed rational tangent/secants on y²=x(x+6)(x+12).
The denominators of the two actual secants are nonzero. -/
theorem rational_tangent_and_chords :
    let t₂ : Rat := (3*6^2+2*18*6+72)/(2*36)
    let x₂ := t₂^2-18-6-6
    let y₂ := -(36+t₂*(x₂-6))
    let t₃ := (y₂-36)/(x₂-6)
    let x₃ := t₃^2-18-x₂-6
    let y₃ := -(y₂+t₃*(x₃-x₂))
    let t₅ := (y₂-y₃)/(x₂-x₃)
    let x₅ := t₅^2-18-x₂-x₃
    x₂≠6 ∧ x₂≠x₃ ∧ x₂=1/4 ∧ y₂= -35/8 ∧ x₃=13254/529 ∧
    x₅=3224708934/2754885169 ∧ (pair.1:Rat)=x₅*(pair.2:Rat) := by decide +kernel

set_option maxRecDepth 20000 in
theorem exact_first_five :
    (List.range 494).filter (fun (i:Nat)=>square (537451489+369572280*(i:Int)))=
      [0,3,4,6,493] := by decide +kernel


/-- Raw physical entry point usable by the finite arithmetic certificate
as well as the Short model; no IntSource is required at this boundary.
The extra label j is measured from the reflected left endpoint. -/
theorem raw_no_fifth_width96 {A r e j t : Int} {q g : Nat}
    (hA : 0<A) (h0 : r^2=A) (hq : 0<q) (hg : 0<g) (gcap : g≤16)
    (eight : 8∣q) (sign : e=1 ∨ e= -1) (co : Int.gcd A (q:Int)=1)
    (same : A*(pair.1-6*pair.2)=(36*pair.2)*(e*(q:Int)*(g:Int)))
    (lo : 6*(g:Int)-96≤j) (hi : j≤96)
    (fresh : j≠0 ∧ j≠3*(g:Int) ∧ j≠4*(g:Int) ∧ j≠6*(g:Int))
    (hit : t^2=A+e*(q:Int)*(g:Int)*6+(q:Int)*j) : False := by
  obtain ⟨ep,anchor,prod,good⟩ := width96_parameters hA h0 hq hg gcap eight sign co same
  have Z : (q:Int)*(g:Int)=369572280 := by
    have E := congrArg (fun n : Nat => (n:Int)) prod
    simp only [Int.natCast_mul] at E
    exact E
  rw [anchor,ep,Int.neg_one_mul,Int.neg_mul,Z] at hit
  have R : t^2=537451489+(q:Int)*j := by exact hit
  rcases physical_width96_offsets hg gcap good prod lo hi R with v|v|v|v
  · exact fresh.1 v
  · exact fresh.2.1 v
  · exact fresh.2.2.1 v
  · exact fresh.2.2.2 v

section Original

variable {K : Nat} (D : IntSource K) (P : NormalizedAt D.n)

/-- Same physical roots: if the projective value for 5 agrees with
the hit, multiply by the actual anchor square. -/
def SameX : Prop := D.pivotSq P*pair.1=D.hitNumerator P*pair.2

private theorem endpoint_hit (key : (P.b,P.c,P.d)=(2,3,6)) :
    (D.x P.endpoint)^2=D.pivotSq P+(P.e*D.stepZ*(P.g:Int))*6 := by
  have ed : P.d=6 := congrArg (fun k => k.2.2) key
  rw [D.hit P.endpoint,P.endpoint_eq,ed,IntSource.pivotSq,D.hit P.pivot]
  grind

theorem actual_signed_slope (key : (P.b,P.c,P.d)=(2,3,6)) (h : SameX D P) :
    D.pivotSq P*(pair.1-6*pair.2)=(36*pair.2)*(P.e*D.stepZ*P.g) := by
  have eb : P.b=2 := congrArg Prod.fst key
  have ec : P.c=3 := congrArg (fun k => k.2.1) key
  unfold SameX IntSource.hitNumerator at h
  rw [eb,ec,endpoint_hit D P key] at h
  change D.pivotSq P*pair.1=
    (2*3*(D.pivotSq P+(P.e*D.stepZ*(P.g:Int))*6))*pair.2 at h
  grind

private theorem index_eq_of_pos_eq {i j : Fin K} (eq : D.n i=D.n j) :
    i=j := by
  by_cases e : i=j
  · exact e
  · have w : i.val<j.val ∨ j.val<i.val := by omega
    rcases w with w|w
    · have z := D.inc i j w
      omega
    · have z := D.inc j i w
      omega

/-- Width96 exclusion using a real extra square in the same integer
source. Nothing is asserted about an arbitrary fifth multiple outside
this interval, or about a different multiplier. -/
theorem no_extra_in_width96 {l u : Int} {f : Fin K}
    (key : (P.b,P.c,P.d)=(2,3,6)) (h : SameX D P) (span : u-l≤96)
    (pivot : l≤(D.n P.pivot:Int) ∧ (D.n P.pivot:Int)≤u)
    (last : l≤(D.n P.endpoint:Int) ∧ (D.n P.endpoint:Int)≤u)
    (extra : l≤(D.n f:Int) ∧ (D.n f:Int)≤u)
    (new : f≠P.pivot ∧ f≠P.slotB ∧ f≠P.slotC ∧ f≠P.endpoint) : False := by
  have slope := actual_signed_slope D P key h
  have qPos : 0<4*D.Q := by have := D.positive; omega
  have pp : 0<D.stepZ := by unfold IntSource.stepZ; omega
  have gp : 0<(P.g:Int) := by have := P.scale; omega
  have head := primitive_orbit (D.pivot_pos P) pp gp P.sign (D.pivot_gcd P) slope
  have ep := head.1
  have e2 : P.b=2 := congrArg Prod.fst key
  have e3 : P.c=3 := congrArg (fun k => k.2.1) key
  have e6 : P.d=6 := congrArg (fun k => k.2.2) key
  have far := P.endpoint_eq
  rw [ep,e6] at far
  have up : P.g≤16 := by omega
  obtain ⟨z,zz⟩ := D.evenQ
  have eight : 8∣4*D.Q := ⟨z,by rw [zz]; omega⟩
  let j : Int := (D.n f:Int)-(D.n P.endpoint:Int)
  have jl : 6*(P.g:Int)-96≤j := by dsimp [j]; omega
  have ju : j≤96 := by dsimp [j]; omega
  have eq : (D.x f)^2=(D.x P.endpoint)^2+D.stepZ*j := by
    rw [D.hit f,D.hit P.endpoint]
    change D.a+D.stepZ*(D.n f:Int)=D.a+D.stepZ*(D.n P.endpoint:Int)+D.stepZ*j
    dsimp only [j]
    grind
  rw [endpoint_hit D P key] at eq
  have s2 := P.slotB_eq
  have s3 := P.slotC_eq
  rw [ep,e2] at s2
  rw [ep,e3] at s3
  have fresh : j≠0 ∧ j≠3*(P.g:Int) ∧ j≠4*(P.g:Int) ∧ j≠6*(P.g:Int) := by
    refine ⟨fun v => new.2.2.2 (index_eq_of_pos_eq D ?_),
      fun v => new.2.2.1 (index_eq_of_pos_eq D ?_),
      fun v => new.2.1 (index_eq_of_pos_eq D ?_),
      fun v => new.1 (index_eq_of_pos_eq D ?_)⟩ <;> dsimp only [j] at v <;> omega
  exact raw_no_fifth_width96 (D.pivot_pos P) (rfl : (D.x P.pivot)^2=D.pivotSq P)
    qPos P.scale up eight P.sign (D.pivot_gcd P) slope jl ju fresh eq

end Original

end StrongRudin.Quartet.Pilot0236.Fifth

#print axioms StrongRudin.Quartet.Pilot0236.Fifth.square_scaling
#print axioms StrongRudin.Quartet.Pilot0236.Fifth.scale_check
#print axioms StrongRudin.Quartet.Pilot0236.Fifth.width96_parameters

#print axioms StrongRudin.Quartet.Pilot0236.Fifth.width96_grid
#print axioms StrongRudin.Quartet.Pilot0236.Fifth.physical_width96_offsets
#print axioms StrongRudin.Quartet.Pilot0236.Fifth.live_fifth_control
#print axioms StrongRudin.Quartet.Pilot0236.Fifth.actual_signed_slope
#print axioms StrongRudin.Quartet.Pilot0236.Fifth.no_extra_in_width96

#print axioms StrongRudin.Quartet.Pilot0236.Fifth.rational_tangent_and_chords
#print axioms StrongRudin.Quartet.Pilot0236.Fifth.exact_first_five

#print axioms StrongRudin.Quartet.Pilot0236.Fifth.raw_no_fifth_width96
