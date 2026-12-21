import StrongRudin.Pilot0146PhysicalThird

/-! The 0236 third orbit needs exactly one additional large step,
q=280. Reuse the existing residue-phase and gap arguments, not a
search over actual progression parameters. -/
namespace StrongRudin.SmallStepPeriods

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3500000 in
theorem checked_280 : CheckQ 280 := by decide +kernel

theorem window_gap_of_profile {q b k i : Nat} (check : CheckQ q)
    (bq : b<q) (prim : Nat.Coprime b q)
    (hk : 9≤k) (hi : i<(residues q b).length) :
    q*(3*k*k-2*k) < 8*((enumerate q (residues q b) (i+(k-1)))^2-
      (enumerate q (residues q b) i)^2) := by
  let l := residues q b
  let c := l.length
  let r := (k-1)%c
  let j := (k-1)/c
  have table := check ⟨b,bq⟩ prim
  change 3*c^2≤8*q ∧ _ at table
  have hc : 0<c := Nat.zero_lt_of_lt (show i<c from hi)
  have rlt : r<c := Nat.mod_lt _ hc
  have kc : k=1+r+c*j := by have e := Nat.mod_add_div (k-1) c; dsimp [r,j]; omega
  have jlow : baseJ c r≤j := baseJ_le hc (by omega)
  obtain ⟨ini,step⟩ := table.2 ⟨i,hi⟩ ⟨r,rlt⟩
  let x := enumerate q l i
  let y := enumerate q l (i+r)
  have T : 0<gapPolynomial q c r x y j :=
    positive_gap (Int.natCast_nonneg _) (by exact_mod_cast table.1) (Int.ofNat_le.mpr jlow) ini step
  have sh : enumerate q l (i+(k-1))=q*j+y := by
    rw [show i+(k-1)= (i+r)+ l.length*j by dsimp [c] at kc; omega,
      enumerate_shift hc]
  have le' : x≤q*j+y := by
    rw [← sh]
    exact Nat.le_of_lt (enumerate_strict hc (by omega))
  have sq : x^2≤(q*j+y)^2 := Nat.pow_le_pow_left le' 2
  have kn : 2*k≤3*k*k := by
    have m := Nat.mul_le_mul_right k (show 2≤3*k by omega)
    simpa only [Nat.mul_assoc] using m
  change q*(3*k*k-2*k) < 8*((enumerate q l (i+(k-1)))^2-x^2)
  rw [sh]
  apply Int.ofNat_lt.mp
  simp only [Int.natCast_mul, Int.natCast_sub kn, Int.natCast_sub sq,
    Int.natCast_add, Int.natCast_pow]
  unfold gapPolynomial at T
  have e : (k:Int) = 1+(r:Int)+(c:Int)*(j:Int) := by
    exact_mod_cast kc
  change (q:Int)*(3*(k:Int)*(k:Int)-2*(k:Int)) < 8*(((q:Int)*j+y)^2-(x:Int)^2)
  rw [show (3:Int)*k*k=3*(k:Int)^2 by grind,e,
    show ((q:Int)*j+y) = y+q*j by omega]
  omega

/-- The original short-gap exclusion given an individual exact
residue-phase profile. -/
theorem excludes_of_profile {q a k : Nat} (hq : 0<q) (check : CheckQ q)
    (prim : Nat.Coprime a q) (hk : 9≤k)
    (x n : Nat → Nat) (inc : ∀ i, i+1<k → x i<x (i+1))
    (hit : ∀ i, i<k → (x i)^2 = a+q*n i)
    (short : 8*(n (k-1)-n 0)≤3*k*k-2*k) : False := by
  have residues_eq : ∀ i, i<k → (x i)^2%q=a%q := by intro i hi; rw [hit i hi]; simp
  have cop : Nat.Coprime (a%q) q := by
    change Nat.gcd (a%q) q=1
    change Nat.gcd a q=1 at prim
    rwa [← Nat.gcd_rec q a,Nat.gcd_comm]
  obtain ⟨i,hi,span⟩ := gap_from_period hq (by omega : 0<k) x inc residues_eq
  have lower := window_gap_of_profile check (Nat.mod_lt _ hq) cop hk hi
  have scale := Nat.mul_le_mul_left 8 span
  have eq : x (k-1)^2-x 0^2=q*(n (k-1)-n 0) := by
    rw [hit (k-1) (by omega),hit 0 (by omega),Nat.add_sub_add_left,←Nat.mul_sub_left_distrib]
  rw [eq,show 8*(q*(n (k-1)-n 0))=q*(8*(n (k-1)-n 0)) by ac_rfl] at scale
  have cap := Nat.mul_le_mul_left q short
  omega

end StrongRudin.SmallStepPeriods

#print axioms StrongRudin.SmallStepPeriods.checked_280
#print axioms StrongRudin.SmallStepPeriods.window_gap_of_profile
#print axioms StrongRudin.SmallStepPeriods.excludes_of_profile

namespace StrongRudin.Quartet.Pilot0236

open StrongRudin.ThirdShortModel StrongRudin.ThirdEarlyRecords

theorem third_fixture :
    let T := ThirdSlope.third 2 3 6
    T.1-6*T.2=362797056*280 ∧ 36*T.2=362797056*529 := by decide +kernel

theorem third_signed_slope {A S : Int}
    (h : let T := ThirdSlope.third 2 3 6; A*(T.1-6*T.2)=(36*T.2)*S) :
    280*A=529*S := by
  dsimp only at h
  rw [third_fixture.1,third_fixture.2] at h
  omega

theorem physical_third_step {A q e g : Int} (hA : 0<A) (hq : 0<q) (hg : 0<g)
    (sign : e=1 ∨ e= -1) (co : Int.gcd A q=1)
    (h : let T := ThirdSlope.third 2 3 6; A*(T.1-6*T.2)=(36*T.2)*(e*q*g)) :
    e=1 ∧ (q∣280) ∧ 280*A=529*(q*g) := by
  have H := third_signed_slope h
  have ep : e=1 := by
    rcases sign with he|he
    · exact he
    · have qp := Int.mul_pos hq hg
      rw [he,Int.neg_one_mul,Int.neg_mul] at H
      omega
  rw [ep,Int.one_mul] at H
  refine ⟨ep,?_,H⟩
  have dp : q∣A*280 := by
    refine ⟨529*g,?_⟩
    have e0 : A*280=280*A := by grind
    have e1 : 529*(q*g)=q*(529*g) := by grind
    exact e0.trans (H.trans e1)
  have dc := (Int.dvd_gcd_mul_iff_dvd_mul (k:=q) (n:=A) (m:=280)).mpr dp
  rwa [Int.gcd_comm q A,co,Int.ofNat_one,Int.one_mul] at dc

/-- The scale-one third orbit is a real primitive quartet, so it must
not be discarded without the actual width or short-list constraint. -/
theorem scale_one_control_parameters {A q e : Int} (hA : 0<A) (hq : 0<q)
    (sign : e=1 ∨ e= -1) (co : Int.gcd A q=1)
    (h : let T := ThirdSlope.third 2 3 6; A*(T.1-6*T.2)=(36*T.2)*(e*q)) :
    A=529 ∧ q=280 ∧ e=1 := by
  have H : let T := ThirdSlope.third 2 3 6; A*(T.1-6*T.2)=(36*T.2)*(e*q*1) := by
    simpa only [Int.mul_one] using h
  obtain ⟨e1,_,eq⟩ := physical_third_step hA hq (by decide : (0:Int)<1) sign co H
  rw [Int.mul_one] at eq
  have d : (529:Int)∣280*A := ⟨q,eq⟩
  have d' := (Int.dvd_gcd_mul_iff_dvd_mul (k:=529) (n:=280) (m:=A)).mpr d
  rw [show Int.gcd 529 280=1 by decide,Int.ofNat_one,Int.one_mul] at d'
  obtain ⟨r,hr⟩ := d'
  have eQ : q=280*r := by rw [hr] at eq; omega
  rw [hr,eQ,Int.gcd_mul_right,show Int.gcd 529 280=1 by decide,Nat.one_mul] at co
  have r1 : r=1 := by omega
  exact ⟨by omega,by omega,e1⟩

private theorem hit_nat {K : Nat} (D : IntSource K) {i : Nat} (hi : i<K) :
    (D.xNat i)^2 = D.a.toNat+(4*D.Q)*D.nNat i := by
  simp only [IntSource.xNat,IntSource.nNat,extendFin_in _ _ hi]
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_pow,Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg D.nonneg,
    Int.toNat_of_nonneg (D.xpos ⟨i,hi⟩)]
  simpa only [Int.natCast_mul] using D.hit ⟨i,hi⟩

private theorem strict_xNat {K : Nat} (D : IntSource K) (i : Nat) (hi : i+1<K) :
    D.xNat i < D.xNat (i+1) := by
  have hi0 : i<K := by omega
  have ni : D.nNat i < D.nNat (i+1) := by
    simp only [IntSource.nNat,extendFin_in _ _ hi,extendFin_in _ _ hi0]
    exact D.inc ⟨i,hi0⟩ ⟨i+1,hi⟩ (Nat.lt_succ_self i)
  have step : 0<4*D.Q := by have := D.positive; omega
  have sq : (D.xNat i)^2 < (D.xNat (i+1))^2 := by
    rw [hit_nat D hi0,hit_nat D hi]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left ni step) _
  by_cases h : D.xNat i < D.xNat (i+1)
  · exact h
  · have r := Nat.pow_le_pow_left (show D.xNat (i+1)≤D.xNat i by omega) 2
    omega

private theorem excludes_step_280 {K : Nat} (D : IntSource K) (h9 : 9≤K)
    (eq : 4*D.Q=280) : False := by
  have step : 0<4*D.Q := by have := D.positive; omega
  have co : Nat.Coprime D.a.toNat (4*D.Q) := by
    have h := D.primitive
    rw [← Int.toNat_of_nonneg D.nonneg,Int.gcd_natCast_natCast] at h
    exact h
  have hlast : K-1<K := by omega
  have Nlast : D.nNat (K-1)<D.N := by
    unfold IntSource.nNat
    rw [extendFin_in _ _ hlast]
    exact D.inside _
  have bnd : 8*(D.nNat (K-1)-D.nNat 0)≤3*K*K-2*K := by
    have := D.quadratic
    omega
  have prof : StrongRudin.SmallStepPeriods.CheckQ (4*D.Q) :=
    by rw [eq]; exact StrongRudin.SmallStepPeriods.checked_280
  exact StrongRudin.SmallStepPeriods.excludes_of_profile step prof
    co h9 D.xNat D.nNat (strict_xNat D) (fun _ h => hit_nat D h) bnd

private theorem divides_280_cut {q : Int} (hq : 0<q) (dq : q∣280) :
    q≤156 ∨ q=280 := by
  by_cases h : q≤156
  · exact Or.inl h
  · obtain ⟨j,hj⟩ := dq
    have jp : 0<j := by
      by_cases h0 : 0<j
      · exact h0
      · have n := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt hq) (show j≤0 by omega)
        omega
    have j1 : j=1 := by
      by_cases h1 : j=1
      · exact h1
      · have f := Int.mul_le_mul_of_nonneg_left (show (2:Int)≤j by omega) (Int.le_of_lt hq)
        omega
    exact Or.inr (by rw [j1,Int.mul_one] at hj; exact hj.symm)

/-- Both orientations and all scales: a physical 0236 quartet in
the actual short-list model cannot have the projective m=3 identity. -/
theorem no_third_flag {K : Nat} (D : IntSource K) (P : NormalizedAt D.n)
    (key : (P.b,P.c,P.d)=(2,3,6)) (h9 : 9≤K) :
    D.projectiveThirdFlag P=false := by
  apply Bool.eq_false_iff.mpr
  intro flag
  have rel := D.slope_of_projective_flag P flag
  have eb : P.b=2 := congrArg Prod.fst key
  have ec : P.c=3 := congrArg (fun k => k.2.1) key
  have ed : P.d=6 := congrArg (fun k => k.2.2) key
  unfold IntSource.thirdPair at rel
  rw [eb,ec,ed] at rel
  have stepPos : 0 < D.stepZ := by have := D.positive; unfold IntSource.stepZ; omega
  have scalePos : 0<(P.g:Int) := by have := P.scale; omega
  have m : let T := ThirdSlope.third 2 3 6
      D.pivotSq P*(T.1-6*T.2)=(36*T.2)*(P.e*D.stepZ*P.g) := by
    dsimp only at rel ⊢
    exact rel
  have dc := (physical_third_step (D.pivot_pos P) stepPos scalePos P.sign
    (D.pivot_gcd P) m).2.1
  rcases divides_280_cut stepPos dc with short | exactStep
  · exact Pilot0146.IntSource.excludes_physical_small_step D h9
      (by unfold IntSource.stepZ at short; omega)
  · exact excludes_step_280 D h9 (by unfold IntSource.stepZ at exactStep; omega)

/-- An actual primitive quartet on the third coordinates. This
progression is not excluded as a four-hit object. -/
theorem live_third_quartet :
    (529:Int)+280*0=23^2 ∧ 529+280*2=33^2 ∧ 529+280*3=37^2 ∧
      529+280*6=47^2 ∧ Int.gcd 529 280=1 ∧
      let T := ThirdSlope.third 2 3 6
      529*(T.1-6*T.2)=(36*T.2)*280 := by decide +kernel

/-- The complete signed interval -1,…,29, stored as offsets plus one.
The fifth hit is genuine at 29, not in either span-seven context. -/
theorem exact_live_first_five :
    (List.range 31).filter (fun (i:Nat) => square (529+280*((i:Int)-1)))=[1,3,4,7,30] := by
  decide +kernel


/-- With scale one, a genuine square at a fifth offset fitting the
span-seven convention would contradict the exact live control, not
the mere existence of the quartet. -/
theorem no_fifth_in_scale_one_third {A q e m r : Int}
    (hA : 0<A) (hq : 0<q) (sign : e=1 ∨ e= -1) (co : Int.gcd A q=1)
    (h : let T := ThirdSlope.third 2 3 6; A*(T.1-6*T.2)=(36*T.2)*(e*q))
    (lo : -1≤m) (hi : m≤7)
    (fresh : m≠0 ∧ m≠2 ∧ m≠3 ∧ m≠6)
    (hit : r^2=A+e*q*m) : False := by
  obtain ⟨a0,q0,e0⟩ := scale_one_control_parameters hA hq sign co h
  rw [a0,q0,e0,Int.one_mul] at hit
  let i := (m+1).toNat
  have ic : (i:Int)=m+1 := Int.toNat_of_nonneg (by omega)
  have hi31 : i<31 := by omega
  have hh : square (529+280*((i:Int)-1))=true := by
    apply square_of_int_root (r:=r)
    rw [ic]
    omega
  have inside : i∈(List.range 31).filter (fun (i:Nat) => square (529+280*((i:Int)-1))) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr hi31,hh⟩
  rw [exact_live_first_five] at inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  omega

section Coordinates

variable {K : Nat} (D : IntSource K) (P : NormalizedAt D.n)

def hitX : Rat := (D.hitNumerator P:Rat)/(D.pivotSq P:Rat)
def hitY : Rat :=
  36*((D.x P.slotB:Rat)/(D.x P.pivot:Rat))*
    ((D.x P.slotC:Rat)/(D.x P.pivot:Rat))*
    ((D.x P.endpoint:Rat)/(D.x P.pivot:Rat))

private theorem factor_div {X A r r0 c t : Int} (hA : 0<A)
    (hR : r0^2=A) (F : X+t*A=c*r^2) :
    (X:Rat)/(A:Rat)+(t:Rat)=(c:Rat)*((r:Rat)/(r0:Rat))^2 := by
  have EF := congrArg (fun n : Int => (n:Rat)) F
  have ER := congrArg (fun n : Int => (n:Rat)) hR
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_pow] at EF ER
  have az : (A:Rat) ≠ 0 := fun z => (show A≠0 by omega) (Rat.intCast_eq_zero_iff.mp z)
  have rz : (r0:Rat) ≠ 0 := by grind
  grind

/-- Explicit factors from the same endpoint and the same two inner
positive square roots of the normalized quartet. -/
theorem affine_factors (key : (P.b,P.c,P.d)=(2,3,6)) :
    hitX D P=6*((D.x P.endpoint:Rat)/(D.x P.pivot:Rat))^2 ∧
    hitX D P+6=12*((D.x P.slotC:Rat)/(D.x P.pivot:Rat))^2 ∧
    hitX D P+12=18*((D.x P.slotB:Rat)/(D.x P.pivot:Rat))^2 := by
  have h := D.projective_square_flags P
  have eb : P.b=2 := congrArg Prod.fst key
  have ec : P.c=3 := congrArg (fun k => k.2.1) key
  have ed : P.d=6 := congrArg (fun k => k.2.2) key
  dsimp only at h
  rw [eb,ec,ed] at h
  obtain ⟨f0,f6,f12⟩ := h
  have A := D.pivot_pos P
  have e0 : D.hitNumerator P+0*D.pivotSq P=6*(D.x P.endpoint)^2 := by
    simp only [Int.zero_mul,Int.add_zero]
    exact f0
  refine ⟨?_,factor_div A rfl f6,factor_div A rfl f12⟩
  simpa only [hitX,Rat.intCast_zero,Rat.intCast_ofNat,Rat.add_zero] using factor_div A rfl e0

/-- Curve E_0236 and its signed slope from exact physical roots.
This is independent of the projective third-flag assumption. -/
theorem curve_and_signed_slope (key : (P.b,P.c,P.d)=(2,3,6)) :
    (hitY D P)^2=(hitX D P)*(hitX D P+6)*(hitX D P+12) ∧
    (D.pivotSq P:Rat)*(hitX D P-6)=36*((P.e*D.stepZ*(P.g:Int):Int):Rat) := by
  obtain ⟨f0,f6,f12⟩ := affine_factors D P key
  constructor
  · rw [f12,f6,f0]
    unfold hitY
    grind
  · have ed : P.d=6 := congrArg (fun k => k.2.2) key
    have R : (D.x P.endpoint)^2=D.pivotSq P+(P.e*D.stepZ*(P.g:Int))*6 := by
      rw [D.hit P.endpoint,P.endpoint_eq,ed,IntSource.pivotSq,D.hit P.pivot]
      grind
    have A := D.pivot_pos P
    have Az : (D.pivotSq P:Rat)≠0 := fun z =>
      (show D.pivotSq P≠0 by omega) (Rat.intCast_eq_zero_iff.mp z)
    have eb : P.b=2 := congrArg Prod.fst key
    have ec : P.c=3 := congrArg (fun k => k.2.1) key
    unfold hitX IntSource.hitNumerator
    rw [eb,ec,R]
    simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_ofNat]
    grind

private theorem root_nonzero (i : Fin K) : D.x i≠0 := by
  intro hz
  have hi := D.hit i
  rw [hz,Int.zero_pow (by decide : (2:Nat)≠0)] at hi
  have G : Int.gcd (D.a+D.stepZ*(D.n i:Int)) D.stepZ=1 := by
    rw [Int.gcd_add_mul_left_left]
    exact D.primitive
  change 0=D.a+D.stepZ*(D.n i:Int) at hi
  rw [← hi,Int.gcd_zero_left] at G
  change 4*D.Q=1 at G
  have := D.positive
  omega

theorem affine_nondegenerate (key : (P.b,P.c,P.d)=(2,3,6)) :
    hitY D P≠0 ∧ hitX D P≠6 := by
  have rz (i : Fin K) : (D.x i:Rat)≠0 := fun z =>
    root_nonzero D i (Rat.intCast_eq_zero_iff.mp z)
  have yn : hitY D P≠0 := by
    unfold hitY
    have x0 := rz P.pivot
    have x1 := rz P.slotB
    have x2 := rz P.slotC
    have x3 := rz P.endpoint
    grind
  refine ⟨yn,?_⟩
  intro hx
  have sl := (curve_and_signed_slope D P key).2
  rw [hx] at sl
  have qz : D.stepZ≠0 := by have := D.positive; unfold IntSource.stepZ; omega
  have gz : (P.g:Int)≠0 := by have := P.scale; omega
  have ez : P.e≠0 := by have := P.sign; omega
  have sz : ((P.e*D.stepZ*(P.g:Int):Int):Rat)≠0 := fun h =>
    Int.mul_ne_zero (Int.mul_ne_zero ez qz) gz (Rat.intCast_eq_zero_iff.mp h)
  grind

theorem actual_abscissa_not_third (key : (P.b,P.c,P.d)=(2,3,6)) (h9 : 9≤K) :
    hitX D P ≠ 13254/529 := by
  intro hx
  have X : let T := ThirdSlope.third 2 3 6; (T.1:Rat)=(13254/529)*(T.2:Rat) :=
    by decide +kernel
  rw [← hx] at X
  have A := D.pivot_pos P
  have Az : (D.pivotSq P:Rat)≠0 := fun z =>
    (show D.pivotSq P≠0 by omega) (Rat.intCast_eq_zero_iff.mp z)
  have flag : D.projectiveThirdFlag P=true := by
    apply decide_eq_true
    dsimp only [IntSource.thirdPair]
    have eb : P.b=2 := congrArg Prod.fst key
    have ec : P.c=3 := congrArg (fun k => k.2.1) key
    have ed : P.d=6 := congrArg (fun k => k.2.2) key
    rw [eb,ec,ed]
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul]
    dsimp only at X
    unfold hitX at X
    change (D.pivotSq P:Rat)*((ThirdSlope.third 2 3 6).1:Rat) =
      (D.hitNumerator P:Rat)*((ThirdSlope.third 2 3 6).2:Rat)
    rw [X]
    grind
  rw [no_third_flag D P key h9] at flag
  contradiction

end Coordinates

/-- The statement uses the four original Fin K witnesses. For a
reflected key, the project's normalizedAt_of_four uses the right
physical endpoint as the anchor. -/
theorem original_quartet_model {K : Nat} (D : IntSource K) (h9 : 9≤K)
    (i j l t : Fin K)
    (ij : D.n i<D.n j) (jl : D.n j<D.n l) (lt' : D.n l<D.n t)
    (key : Search.key (D.n j-D.n i) (D.n l-D.n i) (D.n t-D.n i)=(2,3,6)) :
    ∃ P : NormalizedAt D.n,
      (P.b,P.c,P.d)=(2,3,6) ∧
      ((P.e=1 ∧ P.pivot=i) ∨ (P.e= -1 ∧ P.pivot=t)) ∧
      (hitY D P)^2=(hitX D P)*(hitX D P+6)*(hitX D P+12) ∧
      hitY D P≠0 ∧ hitX D P≠6 ∧ hitX D P≠13254/529 := by
  obtain ⟨P,hP,orient⟩ := normalizedAt_of_four i j l t ij jl lt'
  have f := hP.trans key
  have nd := affine_nondegenerate D P f
  exact ⟨P,f,orient,(curve_and_signed_slope D P f).1,nd.1,nd.2,
    actual_abscissa_not_third D P f h9⟩


end StrongRudin.Quartet.Pilot0236

#print axioms StrongRudin.Quartet.Pilot0236.physical_third_step
#print axioms StrongRudin.Quartet.Pilot0236.scale_one_control_parameters
#print axioms StrongRudin.Quartet.Pilot0236.no_third_flag
#print axioms StrongRudin.Quartet.Pilot0236.live_third_quartet
#print axioms StrongRudin.Quartet.Pilot0236.exact_live_first_five

#print axioms StrongRudin.Quartet.Pilot0236.affine_factors
#print axioms StrongRudin.Quartet.Pilot0236.curve_and_signed_slope
#print axioms StrongRudin.Quartet.Pilot0236.affine_nondegenerate
#print axioms StrongRudin.Quartet.Pilot0236.original_quartet_model

#print axioms StrongRudin.Quartet.Pilot0236.no_fifth_in_scale_one_third
#print axioms StrongRudin.Quartet.Pilot0236.actual_abscissa_not_third
