import StrongRudin.ThirdProjective
import StrongRudin.SmallStepExclusion

/-! Third-multiple obstruction for the normalized 0146 quartet.
The primitive benchmark itself supplies a real width-seven example;
the obstruction uses the actual nonbenchmark and short-span data. -/
namespace StrongRudin.Quartet.Pilot0146

open StrongRudin.ThirdShortModel StrongRudin.ThirdEarlyRecords

theorem third_fixture :
    let T := ThirdSlope.third 1 4 6
    T.1-4*T.2=286654464*24 ∧ 24*T.2=286654464*25 := by decide +kernel

theorem third_signed_slope {A S : Int}
    (h : let T := ThirdSlope.third 1 4 6; A*(T.1-4*T.2)=(24*T.2)*S) :
    24*A=25*S := by
  dsimp only at h
  rw [third_fixture.1,third_fixture.2] at h
  omega

/-- Arbitrary dilation is allowed. Primitivity concerns q, not the
oriented, dilated step ηqg; consequently the conclusion is q | 24. -/
theorem physical_third_step {A q e g : Int} (hA : 0<A) (hq : 0<q) (hg : 0<g)
    (sign : e=1 ∨ e= -1) (co : Int.gcd A q=1)
    (h : let T := ThirdSlope.third 1 4 6; A*(T.1-4*T.2)=(24*T.2)*(e*q*g)) :
    e=1 ∧ (q∣24) ∧ 24*A=25*(q*g) := by
  have H := third_signed_slope h
  have ep : e=1 := by
    rcases sign with he|he
    · exact he
    · have qp := Int.mul_pos hq hg
      rw [he,Int.neg_one_mul,Int.neg_mul] at H
      omega
  rw [ep,Int.one_mul] at H
  refine ⟨ep,?_,H⟩
  have dp : q∣A*24 := by
    refine ⟨25*g,?_⟩
    have e0 : A*24=24*A := by grind
    have e1 : 25*(q*g)=q*(25*g) := by grind
    exact e0.trans (H.trans e1)
  have dc := (Int.dvd_gcd_mul_iff_dvd_mul (k:=q) (n:=A) (m:=24)).mpr dp
  rwa [Int.gcd_comm q A,co,Int.ofNat_one,Int.one_mul] at dc

/-- When the scale is one the primitive third-abscissa progression is
exactly the local benchmark A=25, q=24. It is not a contradiction
without a nonbenchmark hypothesis. -/
theorem scale_one_benchmark {A q e : Int} (hA : 0<A) (hq : 0<q)
    (sign : e=1 ∨ e= -1) (co : Int.gcd A q=1)
    (h : let T := ThirdSlope.third 1 4 6; A*(T.1-4*T.2)=(24*T.2)*(e*q)) :
    A=25 ∧ q=24 ∧ e=1 := by
  have H : let T := ThirdSlope.third 1 4 6; A*(T.1-4*T.2)=(24*T.2)*(e*q*1) := by
    simpa only [Int.mul_one] using h
  obtain ⟨e1,dq,eq⟩ := physical_third_step hA hq (by decide : (0:Int)<1) sign co H
  rw [Int.mul_one] at eq
  have Q := Int.le_of_dvd (by decide : (0:Int)<24) dq
  have d24' : (24:Int)∣25*q := ⟨A,eq.symm⟩
  have dd := (Int.dvd_gcd_mul_iff_dvd_mul (k:=24) (n:=25) (m:=q)).mpr d24'
  rw [show Int.gcd 24 25=1 by decide,Int.ofNat_one,Int.one_mul] at dd
  have L := Int.le_of_dvd hq dd
  exact ⟨by omega,by omega,e1⟩

/-- Reassociate the positive roots from the same indexed Short model;
no alternative progression is reconstructed. -/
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

/-- Peel off the explicit arithmetic for the q≤156 theorem already
checked in the project. The quadratic premise is the actual IntSource
field, not the weaker generic RootData bound. -/
theorem IntSource.excludes_physical_small_step {K : Nat} (D : IntSource K)
    (h9 : 9≤K) (top : 4*D.Q≤156) : False := by
  have step : 0<4*D.Q := by have := D.positive; omega
  obtain ⟨j,hj⟩ := D.evenQ
  have eight : 8∣4*D.Q := ⟨j,by rw [hj]; omega⟩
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
  exact StrongRudin.SmallStepPeriods.excludes_small_step step top eight
    D.different co h9 D.xNat D.nNat (strict_xNat D) (fun _ h => hit_nat D h) bnd

/-- The actual normalized 0146 context reaches precisely the verified
q | 24 reduction and then the existing finite small-step theorem.
The conditional geometric input is the single m=3 projective flag. -/
theorem no_third_flag {K : Nat} (D : IntSource K) (P : NormalizedAt D.n)
    (key : (P.b,P.c,P.d)=(1,4,6)) (h9 : 9≤K) :
    D.projectiveThirdFlag P=false := by
  apply Bool.eq_false_iff.mpr
  intro flag
  have rel := D.slope_of_projective_flag P flag
  have eb : P.b=1 := congrArg Prod.fst key
  have ec : P.c=4 := congrArg (fun k => k.2.1) key
  have ed : P.d=6 := congrArg (fun k => k.2.2) key
  unfold IntSource.thirdPair at rel
  rw [eb,ec,ed] at rel
  have stepPos : 0 < D.stepZ := by have := D.positive; unfold IntSource.stepZ; omega
  have scalePos : 0<(P.g:Int) := by have := P.scale; omega
  have m : let T := ThirdSlope.third 1 4 6
      D.pivotSq P*(T.1-4*T.2)=(24*T.2)*(P.e*D.stepZ*P.g) := by
    dsimp only at rel ⊢
    exact rel
  have dc := (physical_third_step (D.pivot_pos P) stepPos scalePos P.sign
    (D.pivot_gcd P) m).2.1
  have bd := Int.le_of_dvd (by decide : (0:Int)<24) dc
  exact IntSource.excludes_physical_small_step D h9 (by unfold IntSource.stepZ at bd; omega)

/-- Regression: for the standard A=25 and q=24, a genuine fifth
square at m=-1 coexists with the quartet. In the unshifted progression
1+24j the five hit positions are 0,1,2,5,7. -/
theorem benchmark_five :
    (25:Int)-24=1^2 ∧ 25=5^2 ∧ 25+24=7^2 ∧ 25+4*24=11^2 ∧ 25+6*24=13^2 ∧
      Int.gcd 25 24=1 ∧
      let T := ThirdSlope.third 1 4 6
      25*(T.1-4*T.2)=(24*T.2)*24 := by decide +kernel


section Coordinates

variable {K : Nat} (D : IntSource K) (P : NormalizedAt D.n)

def hitX : Rat := (D.hitNumerator P:Rat)/(D.pivotSq P:Rat)
def hitY : Rat :=
  24*((D.x P.slotB:Rat)/(D.x P.pivot:Rat))*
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
theorem affine_factors (key : (P.b,P.c,P.d)=(1,4,6)) :
    hitX D P=4*((D.x P.endpoint:Rat)/(D.x P.pivot:Rat))^2 ∧
    hitX D P+2=6*((D.x P.slotC:Rat)/(D.x P.pivot:Rat))^2 ∧
    hitX D P+20=24*((D.x P.slotB:Rat)/(D.x P.pivot:Rat))^2 := by
  have h := D.projective_square_flags P
  have eb : P.b=1 := congrArg Prod.fst key
  have ec : P.c=4 := congrArg (fun k => k.2.1) key
  have ed : P.d=6 := congrArg (fun k => k.2.2) key
  dsimp only at h
  rw [eb,ec,ed] at h
  obtain ⟨f0,f2,f20⟩ := h
  have A := D.pivot_pos P
  have e0 : D.hitNumerator P+0*D.pivotSq P=4*(D.x P.endpoint)^2 := by
    simp only [Int.zero_mul,Int.add_zero]
    exact f0
  refine ⟨?_,factor_div A rfl f2,factor_div A rfl f20⟩
  simpa only [hitX,Rat.intCast_zero,Rat.intCast_ofNat,Rat.add_zero] using factor_div A rfl e0

/-- Curve E_0146 and its signed slope from exact physical roots.
This is independent of the projective third-flag assumption. -/
theorem curve_and_signed_slope (key : (P.b,P.c,P.d)=(1,4,6)) :
    (hitY D P)^2=(hitX D P)*(hitX D P+2)*(hitX D P+20) ∧
    (D.pivotSq P:Rat)*(hitX D P-4)=24*((P.e*D.stepZ*(P.g:Int):Int):Rat) := by
  obtain ⟨f0,f2,f20⟩ := affine_factors D P key
  constructor
  · rw [f20,f2,f0]
    unfold hitY
    grind
  · have ed : P.d=6 := congrArg (fun k => k.2.2) key
    have R : (D.x P.endpoint)^2=D.pivotSq P+(P.e*D.stepZ*(P.g:Int))*6 := by
      rw [D.hit P.endpoint,P.endpoint_eq,ed,IntSource.pivotSq,D.hit P.pivot]
      grind
    have A := D.pivot_pos P
    have Az : (D.pivotSq P:Rat)≠0 := fun z =>
      (show D.pivotSq P≠0 by omega) (Rat.intCast_eq_zero_iff.mp z)
    have eb : P.b=1 := congrArg Prod.fst key
    have ec : P.c=4 := congrArg (fun k => k.2.1) key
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

theorem affine_nondegenerate (key : (P.b,P.c,P.d)=(1,4,6)) :
    hitY D P≠0 ∧ hitX D P≠4 := by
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

theorem actual_abscissa_not_third (key : (P.b,P.c,P.d)=(1,4,6)) (h9 : 9≤K) :
    hitX D P ≠ 676/25 := by
  intro hx
  have X : let T := ThirdSlope.third 1 4 6; (T.1:Rat)=(676/25)*(T.2:Rat) :=
    by decide +kernel
  rw [← hx] at X
  have A := D.pivot_pos P
  have Az : (D.pivotSq P:Rat)≠0 := fun z =>
    (show D.pivotSq P≠0 by omega) (Rat.intCast_eq_zero_iff.mp z)
  have flag : D.projectiveThirdFlag P=true := by
    apply decide_eq_true
    dsimp only [IntSource.thirdPair]
    have eb : P.b=1 := congrArg Prod.fst key
    have ec : P.c=4 := congrArg (fun k => k.2.1) key
    have ed : P.d=6 := congrArg (fun k => k.2.2) key
    rw [eb,ec,ed]
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul]
    dsimp only at X
    unfold hitX at X
    change (D.pivotSq P:Rat)*((ThirdSlope.third 1 4 6).1:Rat) =
      (D.hitNumerator P:Rat)*((ThirdSlope.third 1 4 6).2:Rat)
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
    (key : Search.key (D.n j-D.n i) (D.n l-D.n i) (D.n t-D.n i)=(1,4,6)) :
    ∃ P : NormalizedAt D.n,
      (P.b,P.c,P.d)=(1,4,6) ∧
      ((P.e=1 ∧ P.pivot=i) ∨ (P.e= -1 ∧ P.pivot=t)) ∧
      (hitY D P)^2=(hitX D P)*(hitX D P+2)*(hitX D P+20) ∧
      hitY D P≠0 ∧ hitX D P≠4 ∧ hitX D P≠676/25 := by
  obtain ⟨P,hP,orient⟩ := normalizedAt_of_four i j l t ij jl lt'
  have f := hP.trans key
  have nd := affine_nondegenerate D P f
  exact ⟨P,f,orient,(curve_and_signed_slope D P f).1,nd.1,nd.2,
    actual_abscissa_not_third D P f h9⟩

theorem exact_benchmark_window :
    (List.range 8).filter (fun (i:Nat) => square (1+24*(i:Int)))=[0,1,2,5,7] := by decide +kernel

end StrongRudin.Quartet.Pilot0146

#print axioms StrongRudin.Quartet.Pilot0146.third_signed_slope
#print axioms StrongRudin.Quartet.Pilot0146.physical_third_step
#print axioms StrongRudin.Quartet.Pilot0146.scale_one_benchmark
#print axioms StrongRudin.Quartet.Pilot0146.IntSource.excludes_physical_small_step
#print axioms StrongRudin.Quartet.Pilot0146.no_third_flag
#print axioms StrongRudin.Quartet.Pilot0146.benchmark_five

#print axioms StrongRudin.Quartet.Pilot0146.affine_factors
#print axioms StrongRudin.Quartet.Pilot0146.curve_and_signed_slope
#print axioms StrongRudin.Quartet.Pilot0146.actual_abscissa_not_third
#print axioms StrongRudin.Quartet.Pilot0146.original_quartet_model

#print axioms StrongRudin.Quartet.Pilot0146.affine_nondegenerate
#print axioms StrongRudin.Quartet.Pilot0146.exact_benchmark_window
