import StrongRudin.Pilot0124RecordIngress
import StrongRudin.QuartetThirdSlope

/-! Physical 0135 ingress for a primitive record of five actual squares
and span at most seven. Both orientations retain the same five hits. -/
namespace StrongRudin.Quartet.Pilot0135

open StrongRudin.Search
open StrongRudin.Quartet.Pilot0124 (RecordRoots)

structure Oriented (n : Fin 5→Nat) where
  j0 : Fin 5
  j1 : Fin 5
  j3 : Fin 5
  j5 : Fin 5
  jF : Fin 5
  dir : Int
  sign : dir=1 ∨ dir= -1
  one_eq : (n j1:Int)=(n j0:Int)+dir
  three_eq : (n j3:Int)=(n j0:Int)+3*dir
  five_eq : (n j5:Int)=(n j0:Int)+5*dir
  fifth_ne : jF ≠ j0 ∧ jF ≠ j1 ∧ jF ≠ j3 ∧ jF ≠ j5

namespace Oriented

variable {q a : Int} {n : Fin 5→Nat}
def fifth (W : Oriented n) : Int := W.dir*((n W.jF:Int)-(n W.j0:Int))
def A (W : Oriented n) (a q : Int) : Int := a+q*(n W.j0:Int)
def S (W : Oriented n) (q : Int) : Int := W.dir*q

theorem fifth_identity (W : Oriented n) :
    (n W.jF:Int)=(n W.j0:Int)+W.dir*W.fifth := by
  unfold fifth
  rcases W.sign with h|h <;> rw [h] <;> omega

theorem step_ne (W : Oriented n) (R : RecordRoots q a n) : W.S q≠0 := by
  have h := R.positive
  unfold S
  rcases W.sign with h|h <;> rw [h] <;> omega

theorem translated_squares (W : Oriented n) (R : RecordRoots q a n) :
    (R.root W.j0)^2=W.A a q ∧ (R.root W.j1)^2=W.A a q+W.S q ∧
    (R.root W.j3)^2=W.A a q+3*W.S q ∧ (R.root W.j5)^2=W.A a q+5*W.S q ∧
    (R.root W.jF)^2=W.A a q+W.fifth*W.S q := by
  simp only [R.square,A,S]
  refine ⟨by grind,?_,?_,?_,?_⟩
  · rw [W.one_eq]; grind
  · rw [W.three_eq]; grind
  · rw [W.five_eq]; grind
  · rw [W.fifth_identity]; grind

theorem anchor_pos (W : Oriented n) (R : RecordRoots q a n) : 0 < W.A a q := by
  rw [← (W.translated_squares R).1]
  have hz : (R.root W.j0)^2≠0 := Int.pow_ne_zero (R.root_ne W.j0)
  have hn := Int.sq_nonneg (R.root W.j0)
  omega

theorem anchor_coprime (W : Oriented n) (R : RecordRoots q a n) : Int.gcd (W.A a q) q=1 := by
  unfold A
  rw [Int.gcd_add_mul_left_left]
  exact R.coprime

theorem possible_fifth_before_fermat (W : Oriented n) (R : RecordRoots q a n) :
    W.fifth= -2 ∨ W.fifth= -1 ∨ W.fifth=2 ∨ W.fifth=4 ∨ W.fifth=6 ∨ W.fifth=7 := by
  have bound (i : Fin 5) : 0≤(n i:Int) ∧ (n i:Int)≤7 := by
    have := R.at_most7 i; omega
  have B0 := bound W.j0
  have B5 := bound W.j5
  have BF := bound W.jF
  have Fv := W.five_eq
  have E := W.fifth_identity
  have rg : -2≤W.fifth ∧ W.fifth≤7 := by
    rcases W.sign with h|h
    · rw [h] at Fv E
      omega
    · rw [h] at Fv E
      omega
  have m0 : W.fifth≠0 := by
    intro h
    have ne := R.position_ne W.fifth_ne.1
    rw [h] at E
    exact ne (by omega)
  have m1 : W.fifth≠1 := by
    intro h
    have ne := R.position_ne W.fifth_ne.2.1
    have one := W.one_eq
    rw [h] at E
    exact ne (by omega)
  have m3 : W.fifth≠3 := by
    intro h
    have ne := R.position_ne W.fifth_ne.2.2.1
    have three := W.three_eq
    rw [h] at E
    exact ne (by omega)
  have m5 : W.fifth≠5 := by
    intro h
    have ne := R.position_ne W.fifth_ne.2.2.2
    rw [h] at E
    exact ne (by omega)
  omega

/-- Fermat at S removes 2 (the hits 0,1,2,3). At 2S it removes −1
and 7 (the applicable four consecutive odd-index positions). -/
theorem only_three_fifth (W : Oriented n) (R : RecordRoots q a n) :
    W.fifth= -2 ∨ W.fifth=4 ∨ W.fifth=6 := by
  have hs := W.step_ne R
  have h2 : 2*W.S q≠0 := by omega
  obtain ⟨e0,e1,e3,e5,eF⟩ := W.translated_squares R
  rcases W.possible_fifth_before_fermat R with h|h|h|h|h|h
  · exact Or.inl h
  · rw [h] at eF
    exact (Fermat0123.no_int_ap (A:=W.A a q-W.S q) (S:=2*W.S q) h2
      (by omega : (R.root W.jF)^2=W.A a q-W.S q)
      (by omega : (R.root W.j1)^2=W.A a q-W.S q+2*W.S q)
      (by omega : (R.root W.j3)^2=W.A a q-W.S q+2*(2*W.S q))
      (by omega : (R.root W.j5)^2=W.A a q-W.S q+3*(2*W.S q))).elim
  · rw [h] at eF
    exact (Fermat0123.no_int_ap hs e0 e1 eF e3).elim
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · rw [h] at eF
    exact (Fermat0123.no_int_ap (A:=W.A a q+W.S q) (S:=2*W.S q) h2 e1
      (by omega : (R.root W.j3)^2=W.A a q+W.S q+2*W.S q)
      (by omega : (R.root W.j5)^2=W.A a q+W.S q+2*(2*W.S q))
      (by omega : (R.root W.jF)^2=W.A a q+W.S q+3*(2*W.S q))).elim

def x (W : Oriented n) (R : RecordRoots q a n) : Rat :=
  3*((R.root W.j5:Rat)/(R.root W.j0:Rat))^2

def y (W : Oriented n) (R : RecordRoots q a n) : Rat :=
  15*((R.root W.j1:Rat)/(R.root W.j0:Rat))*
    ((R.root W.j3:Rat)/(R.root W.j0:Rat))*
    ((R.root W.j5:Rat)/(R.root W.j0:Rat))

private theorem ratio_sq {r r0 A S k : Int} (h0 : r0≠0)
    (e0 : r0^2=A) (er : r^2=A+k*S) :
    ((r:Rat)/(r0:Rat))^2 = 1+(k:Rat)*((S:Rat)/(A:Rat)) := by
  have E := congrArg (fun b : Int => (b:Rat)) e0
  have H := congrArg (fun b : Int => (b:Rat)) er
  simp only [Rat.intCast_pow,Rat.intCast_add,Rat.intCast_mul] at E H
  have nz : (r0:Rat) ≠ 0 := fun h => h0 (Rat.intCast_eq_zero_iff.mp h)
  have na : (A:Rat) ≠ 0 := by grind
  grind

/-- The same four hits give the signed slope on E_0135, anchored at
T=(3,15) on y²=x(x+2)(x+12). No assertion about multiples is used. -/
theorem curve_and_signed_slope (W : Oriented n) (R : RecordRoots q a n) :
    (W.y R)^2 = (W.x R)*(W.x R+2)*(W.x R+12) ∧
    (W.A a q:Rat)*(W.x R-3) = 15*(W.S q:Rat) := by
  obtain ⟨e0,e1,e3,e5,_⟩ := W.translated_squares R
  let rb := (R.root W.j1:Rat)/(R.root W.j0:Rat)
  let rc := (R.root W.j3:Rat)/(R.root W.j0:Rat)
  let rd := (R.root W.j5:Rat)/(R.root W.j0:Rat)
  let t := (W.S q:Rat)/(W.A a q:Rat)
  have z1 : rb^2=1+t := by
    simpa only [Rat.intCast_one,Rat.one_mul] using ratio_sq (R.root_ne W.j0) e0
      (show (R.root W.j1)^2=W.A a q+1*W.S q by simpa only [Int.one_mul] using e1)
  have z3 : rc^2=1+3*t := by
    simpa only [Rat.intCast_ofNat] using ratio_sq (R.root_ne W.j0) e0 e3
  have z5 : rd^2=1+5*t := by
    simpa only [Rat.intCast_ofNat] using ratio_sq (R.root_ne W.j0) e0 e5
  have algebra (r s u t : Rat) (hr : r^2=1+t) (hs : s^2=1+3*t) (hu : u^2=1+5*t) :
      (15*r*s*u)^2 = (3*u^2)*(3*u^2+2)*(3*u^2+12) := by
    calc
      (15*r*s*u)^2 = 225*r^2*s^2*u^2 := by grind
      _ = 225*(1+t)*(1+3*t)*(1+5*t) := by rw [hr,hs,hu]
      _ = (3*u^2)*(3*u^2+2)*(3*u^2+12) := by rw [hu]; grind
  refine ⟨algebra rb rc rd t z1 z3 z5,?_⟩
  change (W.A a q:Rat)*(3*rd^2-3) = 15*(W.S q:Rat)
  rw [z5]
  have A0 : (W.A a q:Rat)≠0 := by
    have hpos := W.anchor_pos R
    exact fun e => (show W.A a q ≠ 0 by omega) (Rat.intCast_eq_zero_iff.mp e)
  dsimp only [t]
  grind

theorem affine_nondegenerate (W : Oriented n) (R : RecordRoots q a n) :
    W.y R ≠ 0 ∧ W.x R ≠ 3 := by
  have z (j : Fin 5) : (R.root j:Rat) ≠ 0 := fun h =>
    R.root_ne j (Rat.intCast_eq_zero_iff.mp h)
  have yn : W.y R ≠ 0 := by
    unfold y
    have z0 := z W.j0
    have z1 := z W.j1
    have z2 := z W.j3
    have z6 := z W.j5
    grind
  refine ⟨yn,fun ex => ?_⟩
  have h := (W.curve_and_signed_slope R).2
  rw [ex] at h
  have sq : (W.S q:Rat) ≠ 0 := fun e => W.step_ne R (Rat.intCast_eq_zero_iff.mp e)
  grind

end Oriented

private theorem fifth_index : ∀ i k l t : Fin 5, i<k → k<l → l<t →
    ∃ f : Fin 5, f≠i ∧ f≠k ∧ f≠l ∧ f≠t := by decide +kernel

theorem orient_of_key {q a : Int} {n : Fin 5→Nat} (R : RecordRoots q a n)
    {i k l t : Fin 5} (ik : i<k) (kl : k<l) (lt' : l<t)
    (hkey : key (n k-n i) (n l-n i) (n t-n i)=(1,3,5)) :
    ∃ W : Oriented n, W.fifth= -2 ∨ W.fifth=4 ∨ W.fifth=6 := by
  have hki := R.increasing ik
  have hlk := R.increasing kl
  have htl := R.increasing lt'
  have ht := R.at_most7 t
  obtain ⟨g,hg,hh⟩ := key_lift (show n k-n i≤n t-n i by omega)
    (show n l-n i≤n t-n i by omega) (show 0<n t-n i by omega)
  rw [hkey] at hh
  dsimp only at hh
  have gap : n t-n i=g*5 := hh.elim (fun p => p.2.2) (fun p => p.2.2)
  have g1 : g=1 := by omega
  rw [g1] at hh
  simp only [Nat.one_mul] at hh
  obtain ⟨f,fi,fk,fl,ft⟩ := fifth_index i k l t ik kl lt'
  rcases hh with ⟨hb,hc,hd⟩ | ⟨hb,hc,hd⟩
  · let W : Oriented n :=
      ⟨i,k,l,t,f,1,Or.inl rfl,by omega,by omega,by omega,fi,fk,fl,ft⟩
    exact ⟨W,W.only_three_fifth R⟩
  · let W : Oriented n :=
      ⟨t,l,k,i,f,-1,Or.inr rfl,by omega,by omega,by omega,ft,fl,fk,fi⟩
    exact ⟨W,W.only_three_fifth R⟩

/-- A real quartet, with a positive primitive physical step. This
prevents promoting a five-hit obstruction to a bare 0135 obstruction. -/
theorem real_quartet_control :
    (121:Int)+168*0=11^2 ∧ 121+168*1=17^2 ∧ 121+168*3=25^2 ∧
      121+168*5=31^2 ∧ Int.gcd 121 168 = 1 := by decide +kernel

namespace Residues

def sq (p : Nat) (x : Int) : Bool :=
  (List.range p).any fun r => decide (((r:Int)^2)%(p:Int)=x%(p:Int))

def live (p : Nat) (m A S : Int) : Bool :=
  sq p A && sq p (A+S) && sq p (A+3*S) && sq p (A+5*S) && sq p (A+m*S)

def cut (p : Nat) (m : Int) : Prop :=
  ∀ a s : Fin p, s.val ≠ 0 → live p m a.val s.val = false

theorem cut3 (m : Int) (h : m= -2 ∨ m=4 ∨ m=6) : cut 3 m := by
  rcases h with rfl|rfl|rfl <;> unfold cut <;> decide +kernel
theorem cut7 (m : Int) (h : m= -2 ∨ m=4 ∨ m=6) : cut 7 m := by
  rcases h with rfl|rfl|rfl <;> unfold cut <;> decide +kernel
theorem cut17 (m : Int) (h : m= -2 ∨ m=4 ∨ m=6) : cut 17 m := by
  rcases h with rfl|rfl|rfl <;> unfold cut <;> decide +kernel
theorem cut13_m2 : cut 13 (-2) := by unfold cut; decide +kernel
theorem cut5_4 : cut 5 4 := by unfold cut; decide +kernel
theorem cut19_4 : cut 19 4 := by unfold cut; decide +kernel
theorem cut23_4 : cut 23 4 := by unfold cut; decide +kernel
theorem cut11_6 : cut 11 6 := by unfold cut; decide +kernel
theorem cut13_6 : cut 13 6 := by unfold cut; decide +kernel
theorem cut19_6 : cut 19 6 := by unfold cut; decide +kernel

private theorem sq_of_square {p : Nat} (hp : 0<p) {r x : Int} (e : r^2=x) : sq p x=true := by
  let s := (r%(p:Int)).toNat
  have P : 0<(p:Int) := by omega
  have nn := Int.emod_nonneg r (show (p:Int)≠0 by omega)
  have s_eq : (s:Int)=r%(p:Int) := Int.toNat_of_nonneg nn
  have lt_p := Int.emod_lt_of_pos r P
  apply List.any_eq_true.mpr
  refine ⟨s,List.mem_range.mpr (by omega),decide_eq_true ?_⟩
  rw [← e,s_eq]
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
  exact (Int.mul_emod r r p).symm

private theorem cong (p : Nat) (A S k : Int) :
    (A%(p:Int)+k*(S%(p:Int)))%(p:Int)=(A+k*S)%(p:Int) := by
  have e := Int.mul_emod k S (p:Int)
  have f := Int.mul_emod k (S%(p:Int)) (p:Int)
  rw [Int.emod_emod,← e] at f
  rw [Int.add_emod (A%(p:Int)), Int.emod_emod, f, ← Int.add_emod]

private theorem live_reduce (p : Nat) (m A S : Int) :
    live p m (A%(p:Int)) (S%(p:Int)) = live p m A S := by
  simp only [live,sq,Int.emod_emod]
  rw [Int.add_emod A S (p:Int),cong p A S 3,cong p A S 5,cong p A S m]

theorem step_dvd_of_cut {q a : Int} {n : Fin 5 → Nat} {p : Nat}
    (W : Oriented n) (R : RecordRoots q a n) (hp : 0<p) (B : cut p W.fifth) :
    (p:Int) ∣ q := by
  let A := W.A a q
  let S := W.S q
  let x := (A%(p:Int)).toNat
  let y := (S%(p:Int)).toNat
  have P : 0 < (p:Int) := by omega
  have XA : (x:Int)=A%(p:Int) := Int.toNat_of_nonneg
    (Int.emod_nonneg A (show (p:Int)≠0 by omega))
  have YS : (y:Int)=S%(p:Int) := Int.toNat_of_nonneg
    (Int.emod_nonneg S (show (p:Int)≠0 by omega))
  have Xl : x<p := by have := Int.emod_lt_of_pos A P; omega
  have Yl : y<p := by have := Int.emod_lt_of_pos S P; omega
  obtain ⟨e0,e1,e3,e5,eF⟩ := W.translated_squares R
  have accepted : live p W.fifth A S = true := by
    unfold live
    rw [sq_of_square hp e0,sq_of_square hp e1,sq_of_square hp e3,sq_of_square hp e5,
      sq_of_square hp eF]
    rfl
  have zy : y=0 := by
    by_cases hy : y=0
    · exact hy
    · have refused := B ⟨x,Xl⟩ ⟨y,Yl⟩ hy
      change live p W.fifth (x:Int) (y:Int) = false at refused
      rw [XA,YS,live_reduce,accepted] at refused
      contradiction
  have ds : (p:Int) ∣ S := by
    apply Int.dvd_of_emod_eq_zero
    rw [← YS,zy]
    rfl
  change (p:Int) ∣ W.dir*q at ds
  rcases W.sign with h|h
  · simpa only [h,Int.one_mul] using ds
  · rw [h,Int.neg_one_mul] at ds
    exact Int.dvd_neg.mp ds

private theorem merge {a b q : Int} (hq : 0≤q) (da : a∣q) (db : b∣q) :
    (Int.lcm a b:Int)∣q := by
  have e := Int.natAbs_of_nonneg hq
  have d (m : Int) (h : m∣q) : m∣(q.natAbs:Int) := by rwa [e]
  have h := Int.ofNat_dvd.mpr (Int.lcm_dvd (d a da) (d b db))
  rwa [e] at h

/-- Exact divisibility constraints for the three remaining contexts.
No assumptions on the sign of the physical reflection enter these cuts. -/
theorem constraints {q a : Int} {n : Fin 5→Nat} (W : Oriented n) (R : RecordRoots q a n) :
    (2856:Int)∣q ∧ (W.fifth= -2 → (37128:Int)∣q) ∧
    (W.fifth=4 → (6240360:Int)∣q) ∧ (W.fifth=6 → (7759752:Int)∣q) := by
  have f := W.only_three_fifth R
  have d3 := step_dvd_of_cut W R (by decide) (cut3 _ f)
  have d7 := step_dvd_of_cut W R (by decide) (cut7 _ f)
  have d17 := step_dvd_of_cut W R (by decide) (cut17 _ f)
  have qp := Int.le_of_lt R.positive
  have d24 : (24:Int)∣q := merge qp R.eight d3
  have d168 : (168:Int)∣q := merge qp d24 d7
  have common : (2856:Int)∣q := merge qp d168 d17
  refine ⟨common,?_,?_,?_⟩
  · intro e
    exact merge qp common (step_dvd_of_cut W R (by decide) (e ▸ cut13_m2))
  · intro e
    have d5 := step_dvd_of_cut W R (by decide) (e ▸ cut5_4)
    have d19 := step_dvd_of_cut W R (by decide) (e ▸ cut19_4)
    have d23 := step_dvd_of_cut W R (by decide) (e ▸ cut23_4)
    have d14280 : (14280:Int)∣q := merge qp common d5
    have d271320 : (271320:Int)∣q := merge qp d14280 d19
    exact merge qp d271320 d23
  · intro e
    have d11 := step_dvd_of_cut W R (by decide) (e ▸ cut11_6)
    have d13 := step_dvd_of_cut W R (by decide) (e ▸ cut13_6)
    have d19 := step_dvd_of_cut W R (by decide) (e ▸ cut19_6)
    have d31416 : (31416:Int)∣q := merge qp common d11
    have d408408 : (408408:Int)∣q := merge qp d31416 d13
    exact merge qp d408408 d19

end Residues


namespace Oriented

variable {q a : Int} {n : Fin 5→Nat}

theorem exact_third_fixture :
    let T := ThirdSlope.third 1 3 5
    121*(T.1:Rat)=2883*(T.2:Rat) ∧ T.2≠0 := by decide +kernel

/-- If the same hit has the special third abscissa, its primitive
progression is exactly A=121, q=168, with forward orientation. -/
theorem third_imposes_known_progression (W : Oriented n) (R : RecordRoots q a n)
    (h : let T := ThirdSlope.third 1 3 5; (T.1:Rat)=W.x R*(T.2:Rat)) :
    W.A a q=121 ∧ q=168 ∧ W.dir=1 := by
  dsimp only at h
  have f := exact_third_fixture
  dsimp only at f
  have g := f.1
  rw [h] at g
  have den : ((ThirdSlope.third 1 3 5).2:Rat)≠0 := fun e =>
    f.2 (Rat.intCast_eq_zero_iff.mp e)
  have xeq : 121*W.x R=2883 := by grind
  have sl := (W.curve_and_signed_slope R).2
  have sq : 168*W.A a q=121*W.S q := by
    apply Rat.intCast_inj.mp
    simp only [Rat.intCast_mul,Rat.intCast_ofNat]
    grind
  have co : Int.gcd (W.A a q) (W.S q)=1 := by
    unfold S
    rcases W.sign with e|e
    · simpa only [e,Int.one_mul] using W.anchor_coprime R
    · rw [e,Int.neg_one_mul,Int.gcd_neg]
      exact W.anchor_coprime R
  have dvdA : (121:Int)∣W.A a q := by
    have D : (121:Int)∣168*W.A a q := ⟨W.S q,sq⟩
    have D' := (Int.dvd_gcd_mul_iff_dvd_mul (k:=121) (n:=168) (m:=W.A a q)).mpr D
    rwa [show Int.gcd 121 168=1 by decide,Int.ofNat_one,Int.one_mul] at D'
  obtain ⟨z,zA⟩ := dvdA
  have zS : W.S q=168*z := by rw [zA] at sq; omega
  rw [zA,zS,Int.gcd_mul_right,
    show Int.gcd 121 168=1 by decide,Nat.one_mul] at co
  have ap := W.anchor_pos R
  have one : z=1 := by omega
  rw [one,Int.mul_one] at zS zA
  have hq := R.positive
  unfold S at zS
  rcases W.sign with e|e
  · exact ⟨zA,by rw [e] at zS; omega,e⟩
  · rw [e] at zS
    omega

theorem no_fifth_in_third_orbit (W : Oriented n) (R : RecordRoots q a n)
    (h : let T := ThirdSlope.third 1 3 5; (T.1:Rat)=W.x R*(T.2:Rat)) : False := by
  have eq := (W.third_imposes_known_progression R h).2.1
  have d := (Residues.constraints W R).1
  rw [eq] at d
  exact (by decide : ¬ (2856:Int)∣168) d

private theorem index_lt_of_pos_lt (R : RecordRoots q a n) {i j : Fin 5}
    (h : n i<n j) : i<j := by
  by_cases h' : i<j
  · exact h'
  · have le : j<i ∨ i=j := by omega
    rcases le with hlt|rfl
    · have := R.increasing hlt
      omega
    · omega

def HasKey (n : Fin 5→Nat) (k : Shape) : Prop :=
  ∃ (i j l t : Fin 5), i<j ∧ j<l ∧ l<t ∧
    key (n j-n i) (n l-n i) (n t-n i)=k

/-- Each of the three surviving contexts already contains an actual key
from the alternative smaller cover. No new quartet roots are chosen. -/
theorem alternative_cover_keys (W : Oriented n) (R : RecordRoots q a n) :
    (W.fifth= -2 → HasKey n (2,3,5)) ∧
    (W.fifth=4 → HasKey n (1,2,5)) ∧
    (W.fifth=6 → HasKey n (1,5,6)) := by
  have e1 := W.one_eq
  have e3 := W.three_eq
  have e5 := W.five_eq
  have eF := W.fifth_identity
  refine ⟨?_,?_,?_⟩
  · intro m
    rw [m] at eF
    rcases W.sign with h|h
    · rw [h] at e1 e3 eF
      refine ⟨W.jF,W.j0,W.j1,W.j3,index_lt_of_pos_lt R (by omega),
        index_lt_of_pos_lt R (by omega),index_lt_of_pos_lt R (by omega),?_⟩
      rw [show n W.j0-n W.jF=2 by omega,show n W.j1-n W.jF=3 by omega,
          show n W.j3-n W.jF=5 by omega]
      decide +kernel
    · rw [h] at e1 e3 eF
      refine ⟨W.j3,W.j1,W.j0,W.jF,index_lt_of_pos_lt R (by omega),
        index_lt_of_pos_lt R (by omega),index_lt_of_pos_lt R (by omega),?_⟩
      rw [show n W.j1-n W.j3=2 by omega,show n W.j0-n W.j3=3 by omega,
        show n W.jF-n W.j3=5 by omega]
      decide +kernel
  · intro m
    rw [m] at eF
    rcases W.sign with h|h
    · rw [h] at e3 e5 eF
      refine ⟨W.j0,W.j3,W.jF,W.j5,index_lt_of_pos_lt R (by omega),
        index_lt_of_pos_lt R (by omega),index_lt_of_pos_lt R (by omega),?_⟩
      rw [show n W.j3-n W.j0=3 by omega,show n W.jF-n W.j0=4 by omega,
        show n W.j5-n W.j0=5 by omega]
      decide +kernel
    · rw [h] at e3 e5 eF
      refine ⟨W.j5,W.jF,W.j3,W.j0,index_lt_of_pos_lt R (by omega),
        index_lt_of_pos_lt R (by omega),index_lt_of_pos_lt R (by omega),?_⟩
      rw [show n W.jF-n W.j5=1 by omega,show n W.j3-n W.j5=2 by omega,
        show n W.j0-n W.j5=5 by omega]
      decide +kernel
  · intro m
    rw [m] at eF
    rcases W.sign with h|h
    · rw [h] at e1 e5 eF
      refine ⟨W.j0,W.j1,W.j5,W.jF,index_lt_of_pos_lt R (by omega),
        index_lt_of_pos_lt R (by omega),index_lt_of_pos_lt R (by omega),?_⟩
      rw [show n W.j1-n W.j0=1 by omega,show n W.j5-n W.j0=5 by omega,
        show n W.jF-n W.j0=6 by omega]
      decide +kernel
    · rw [h] at e1 e5 eF
      refine ⟨W.jF,W.j5,W.j1,W.j0,index_lt_of_pos_lt R (by omega),
        index_lt_of_pos_lt R (by omega),index_lt_of_pos_lt R (by omega),?_⟩
      rw [show n W.j5-n W.jF=1 by omega,show n W.j1-n W.jF=5 by omega,
        show n W.j0-n W.jF=6 by omega]
      decide +kernel

end Oriented

end StrongRudin.Quartet.Pilot0135

#print axioms StrongRudin.Quartet.Pilot0135.Oriented.only_three_fifth
#print axioms StrongRudin.Quartet.Pilot0135.Oriented.anchor_pos
#print axioms StrongRudin.Quartet.Pilot0135.Oriented.anchor_coprime
#print axioms StrongRudin.Quartet.Pilot0135.Oriented.curve_and_signed_slope
#print axioms StrongRudin.Quartet.Pilot0135.Oriented.affine_nondegenerate
#print axioms StrongRudin.Quartet.Pilot0135.orient_of_key
#print axioms StrongRudin.Quartet.Pilot0135.real_quartet_control

#print axioms StrongRudin.Quartet.Pilot0135.Residues.constraints

#print axioms StrongRudin.Quartet.Pilot0135.Oriented.exact_third_fixture
#print axioms StrongRudin.Quartet.Pilot0135.Oriented.third_imposes_known_progression
#print axioms StrongRudin.Quartet.Pilot0135.Oriented.no_fifth_in_third_orbit
#print axioms StrongRudin.Quartet.Pilot0135.Oriented.alternative_cover_keys
