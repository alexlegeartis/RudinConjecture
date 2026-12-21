import StrongRudin.ShapeLift
import StrongRudin.Fermat0123Descent

namespace StrongRudin.Quartet.Pilot0124.RecordExtras

/-- A translated or reflected literal 0124 quartet in a span-7 block
can receive a fifth hit only at seven relative positions. The two
marked positions produce four consecutive hits and are handled
separately by the Fermat exclusion. -/
theorem oriented_fifth {lo hi a x dir : Int}
    (dir_cases : dir=1 ∨ dir= -1)
    (span : hi-lo≤7)
    (aIn : lo≤a ∧ a≤hi)
    (fourIn : lo≤a+4*dir ∧ a+4*dir≤hi)
    (xIn : lo≤x ∧ x≤hi)
    (fresh : x≠a ∧ x≠a+dir ∧ x≠a+2*dir ∧ x≠a+4*dir) :
    let m := dir*(x-a)
    m= -1 ∨ m=3 ∨ m= -3 ∨ m= -2 ∨ m=5 ∨ m=6 ∨ m=7 := by
  dsimp only
  rcases dir_cases with rfl|rfl
  · simp only [Int.mul_one,Int.one_mul] at *
    omega
  · simp only [Int.neg_one_mul,Int.mul_neg_one] at *
    omega

/-- Both Fermat positions give a full four-term arithmetic progression
inside the selected five integer values, in the same orientation. -/
theorem fermat_subblock {a dir x : Int} (h : dir=1 ∨ dir= -1)
    (bad : dir*(x-a)= -1 ∨ dir*(x-a)=3) :
    (∃ b : Int, b=x ∧ b+dir=a ∧ b+2*dir=a+dir ∧ b+3*dir=a+2*dir) ∨
    (a+3*dir=x) := by
  rcases h with rfl|rfl
  · simp only [Int.one_mul,Int.mul_one] at *
    rcases bad with bad|bad
    · exact Or.inl ⟨x,rfl,by omega,by omega,by omega⟩
    · exact Or.inr (by omega)
  · simp only [Int.neg_one_mul,Int.mul_neg_one] at *
    rcases bad with bad|bad
    · exact Or.inl ⟨x,rfl,by omega,by omega,by omega⟩
    · exact Or.inr (by omega)

/-- A regression witness: the quartet is real, and may even have a
fifth square outside the target record window. -/
theorem real_quartet_control :
    (49:Int)+120*0=7*7 ∧ 49+120*1=13*13 ∧ 49+120*2=17*17 ∧
      49+120*4=23*23 ∧ 49+120*11=37*37 := by decide +kernel

end StrongRudin.Quartet.Pilot0124.RecordExtras

#print axioms StrongRudin.Quartet.Pilot0124.RecordExtras.oriented_fifth
#print axioms StrongRudin.Quartet.Pilot0124.RecordExtras.fermat_subblock
#print axioms StrongRudin.Quartet.Pilot0124.RecordExtras.real_quartet_control


/-! Ingress for the literal 0124 quartet in the five-hit record
window. Positions and roots come from one physical progression. -/
namespace StrongRudin.Quartet.Pilot0124

open StrongRudin.Search

structure RecordRoots (q a : Int) (n : Fin 5 → Nat) where
  root : Fin 5 → Int
  increasing : ∀ {i k : Fin 5}, i < k → n i < n k
  span : n 4 ≤ 7
  positive : 0 < q
  eight : 8 ∣ q
  coprime : Int.gcd a q = 1
  square : ∀ i, (root i)^2 = q*(n i:Int)+a

namespace RecordRoots

variable {q a : Int} {n : Fin 5 → Nat}

theorem root_ne (R : RecordRoots q a n) (i : Fin 5) : R.root i ≠ 0 := by
  intro hz
  have hc : Int.gcd ((R.root i)^2) q=1 := by
    rw [R.square i,Int.add_comm (q*(n i:Int)) a,Int.gcd_add_mul_left_left]
    exact R.coprime
  rw [show (R.root i)^2=0 by simp [hz],Int.gcd_zero_left] at hc
  have h8 := Int.le_of_dvd R.positive R.eight
  have hq := R.positive
  omega

theorem at_most7 (R : RecordRoots q a n) (i : Fin 5) : n i ≤ 7 := by
  by_cases hi : i = 4
  · subst i; exact R.span
  · have H : i < (4:Fin 5) := by omega
    exact Nat.le_trans (Nat.le_of_lt (R.increasing H)) R.span

theorem position_ne (R : RecordRoots q a n) {i k : Fin 5} (h : i ≠ k) : n i ≠ n k := by
  by_cases hi : i < k
  · exact Nat.ne_of_lt (R.increasing hi)
  · have hk : k < i := by omega
    exact Ne.symm (Nat.ne_of_lt (R.increasing hk))

end RecordRoots

structure Oriented (n : Fin 5 → Nat) where
  j0 : Fin 5
  j1 : Fin 5
  j2 : Fin 5
  j4 : Fin 5
  jF : Fin 5
  dir : Int
  sign : dir=1 ∨ dir= -1
  one_eq : (n j1:Int)=(n j0:Int)+dir
  two_eq : (n j2:Int)=(n j0:Int)+2*dir
  four_eq : (n j4:Int)=(n j0:Int)+4*dir
  fifth_ne : jF ≠ j0 ∧ jF ≠ j1 ∧ jF ≠ j2 ∧ jF ≠ j4

namespace Oriented

variable {q a : Int} {n : Fin 5 → Nat}

def fifth (W : Oriented n) : Int := W.dir*((n W.jF:Int)-(n W.j0:Int))
def A (W : Oriented n) (a q : Int) : Int := a+q*(n W.j0:Int)
def S (W : Oriented n) (q : Int) : Int := W.dir*q

theorem fifth_identity (W : Oriented n) :
    (n W.jF:Int)=(n W.j0:Int)+W.dir*W.fifth := by
  unfold fifth
  rcases W.sign with h|h <;> rw [h] <;> omega

theorem admissible_fifth (W : Oriented n) (R : RecordRoots q a n) :
    W.fifth = -3 ∨ W.fifth = -2 ∨ W.fifth = 5 ∨ W.fifth = 6 ∨ W.fifth = 7 := by
  have outside : (n W.jF:Int) ≠ n W.j0 ∧ (n W.jF:Int) ≠ n W.j0+W.dir ∧
      (n W.jF:Int) ≠ n W.j0+2*W.dir ∧ (n W.jF:Int) ≠ n W.j0+4*W.dir := by
    rw [← W.one_eq,← W.two_eq,← W.four_eq]
    exact ⟨by exact fun h => R.position_ne W.fifth_ne.1 (by omega),
      by exact fun h => R.position_ne W.fifth_ne.2.1 (by omega),
      by exact fun h => R.position_ne W.fifth_ne.2.2.1 (by omega),
      by exact fun h => R.position_ne W.fifth_ne.2.2.2 (by omega)⟩
  have upper (i : Fin 5) : 0 ≤ (n i:Int) ∧ (n i:Int) ≤ 7 := by
    have := R.at_most7 i
    omega
  have L := RecordExtras.oriented_fifth (lo:=0) (hi:=7) W.sign (by decide)
    (upper W.j0) (W.four_eq ▸ upper W.j4) (upper W.jF) outside
  change W.fifth = -1 ∨ W.fifth = 3 ∨ _ at L
  have SquareAt (j : Fin 5) : ∃ r : Int, r^2=a+q*(n j:Int) :=
    ⟨R.root j,(R.square j).trans (Int.add_comm ..)⟩
  have hq : q ≠ 0 := by have := R.positive; omega
  rcases L with wrong | wrong | pass
  · have hF := W.fifth_identity
    rw [wrong] at hF
    exact (Fermat0123.forbid_actual_0123 (ρ:=1) hq (by decide) W.sign
      (by omega : (n W.j0:Int)=(n W.jF:Int)+W.dir*1)
      (by have := W.one_eq; omega : (n W.j1:Int)=(n W.jF:Int)+2*(W.dir*1))
      (by have := W.two_eq; omega : (n W.j2:Int)=(n W.jF:Int)+3*(W.dir*1))
      (SquareAt W.jF) (SquareAt W.j0) (SquareAt W.j1) (SquareAt W.j2)).elim
  · have hF := W.fifth_identity
    rw [wrong] at hF
    exact (Fermat0123.forbid_actual_0123 (ρ:=1) hq (by decide) W.sign
      (by have := W.one_eq; omega : (n W.j1:Int)=(n W.j0:Int)+W.dir*1)
      (by have := W.two_eq; omega : (n W.j2:Int)=(n W.j0:Int)+2*(W.dir*1))
      (by omega : (n W.jF:Int)=(n W.j0:Int)+3*(W.dir*1))
      (SquareAt W.j0) (SquareAt W.j1) (SquareAt W.j2) (SquareAt W.jF)).elim
  · exact pass

theorem translated_squares (W : Oriented n) (R : RecordRoots q a n) :
    (R.root W.j0)^2 = W.A a q ∧
    (R.root W.j1)^2 = W.A a q+W.S q ∧
    (R.root W.j2)^2 = W.A a q+2*W.S q ∧
    (R.root W.j4)^2 = W.A a q+4*W.S q ∧
    (R.root W.jF)^2 = W.A a q+W.fifth*W.S q := by
  simp only [R.square, A, S]
  refine ⟨by grind, ?_, ?_, ?_, ?_⟩
  · rw [W.one_eq]; grind
  · rw [W.two_eq]; grind
  · rw [W.four_eq]; grind
  · rw [W.fifth_identity]; grind

/-- The two alternate fifth positions −2 and 6 give four square
terms at step 2S, not S. The arbitrary-step Fermat theorem removes
them too. -/
theorem only_three_fifth (W : Oriented n) (R : RecordRoots q a n) :
    W.fifth = -3 ∨ W.fifth = 5 ∨ W.fifth = 7 := by
  have hs : W.S q ≠ 0 := by
    have hp := R.positive
    unfold S
    rcases W.sign with sg|sg <;> rw [sg] <;> omega
  obtain ⟨e0,_,e2,e4,eF⟩ := W.translated_squares R
  rcases W.admissible_fifth R with hm | hm | hm | hm | hm
  · exact Or.inl hm
  · rw [hm] at eF
    have hz : 2*W.S q≠0 := by omega
    exact (Fermat0123.no_int_ap (A:=W.A a q-2*W.S q) (S:=2*W.S q) hz
      (show (R.root W.jF)^2=W.A a q-2*W.S q by omega)
      (show (R.root W.j0)^2=W.A a q-2*W.S q+2*W.S q by omega)
      (show (R.root W.j2)^2=W.A a q-2*W.S q+2*(2*W.S q) by omega)
      (show (R.root W.j4)^2=W.A a q-2*W.S q+3*(2*W.S q) by omega)).elim
  · exact Or.inr (Or.inl hm)
  · rw [hm] at eF
    have hz : 2*W.S q≠0 := by omega
    exact (Fermat0123.no_int_ap (A:=W.A a q) (S:=2*W.S q) hz
      e0 e2 (show (R.root W.j4)^2=W.A a q+2*(2*W.S q) by omega)
      (show (R.root W.jF)^2=W.A a q+3*(2*W.S q) by omega)).elim
  · exact Or.inr (Or.inr hm)

theorem anchor_positive (W : Oriented n) (R : RecordRoots q a n) : 0 < W.A a q := by
  rw [← (W.translated_squares R).1]
  have h0 : (R.root W.j0)^2 ≠ 0 := Int.pow_ne_zero (R.root_ne W.j0)
  have hn := Int.sq_nonneg (R.root W.j0)
  omega

theorem anchor_coprime (W : Oriented n) (R : RecordRoots q a n) : Int.gcd (W.A a q) q=1 := by
  unfold A
  rw [Int.gcd_add_mul_left_left]
  exact R.coprime


def x (W : Oriented n) (R : RecordRoots q a n) : Rat :=
  2*((R.root W.j4:Rat)/(R.root W.j0:Rat))^2

def y (W : Oriented n) (R : RecordRoots q a n) : Rat :=
  8*((R.root W.j1:Rat)/(R.root W.j0:Rat))*
    ((R.root W.j2:Rat)/(R.root W.j0:Rat))*
    ((R.root W.j4:Rat)/(R.root W.j0:Rat))

private theorem ratio_sq {r r0 A S k : Int} (h0 : r0≠0)
    (e0 : r0^2=A) (er : r^2=A+k*S) :
    ((r:Rat)/(r0:Rat))^2 = 1+(k:Rat)*((S:Rat)/(A:Rat)) := by
  have E := congrArg (fun b : Int => (b:Rat)) e0
  have H := congrArg (fun b : Int => (b:Rat)) er
  simp only [Rat.intCast_pow,Rat.intCast_add,Rat.intCast_mul] at E H
  have nz : (r0:Rat) ≠ 0 := fun h => h0 (Rat.intCast_eq_zero_iff.mp h)
  have na : (A:Rat) ≠ 0 := by grind
  grind

/-- Same four physical roots give the exact affine equation on the
fixed curve y²=x(x+2)(x+6), and the orientation is still in its slope. -/
theorem curve_and_signed_slope (W : Oriented n) (R : RecordRoots q a n) :
    (W.y R)^2 = (W.x R)*(W.x R+2)*(W.x R+6) ∧
    (W.A a q:Rat)*(W.x R-2) = 8*(W.S q:Rat) := by
  obtain ⟨e0,e1,e2,e4,_⟩ := W.translated_squares R
  let rb := (R.root W.j1:Rat)/(R.root W.j0:Rat)
  let rc := (R.root W.j2:Rat)/(R.root W.j0:Rat)
  let rd := (R.root W.j4:Rat)/(R.root W.j0:Rat)
  let t := (W.S q:Rat)/(W.A a q:Rat)
  have z1 : rb^2=1+t := by
    simpa only [Rat.intCast_one,Rat.one_mul] using ratio_sq (R.root_ne W.j0) e0
      (show (R.root W.j1)^2=W.A a q+1*W.S q by simpa only [Int.one_mul] using e1)
  have z2 : rc^2=1+2*t := by
    simpa only [Rat.intCast_ofNat] using ratio_sq (R.root_ne W.j0) e0 e2
  have z4 : rd^2=1+4*t := by
    simpa only [Rat.intCast_ofNat] using ratio_sq (R.root_ne W.j0) e0 e4
  have algebra (r s u t : Rat) (hr : r^2=1+t) (hs : s^2=1+2*t) (hu : u^2=1+4*t) :
      (8*r*s*u)^2 = (2*u^2)*(2*u^2+2)*(2*u^2+6) := by
    calc
      (8*r*s*u)^2 = 64*r^2*s^2*u^2 := by grind
      _ = 64*(1+t)*(1+2*t)*(1+4*t) := by rw [hr,hs,hu]
      _ = (2*u^2)*(2*u^2+2)*(2*u^2+6) := by rw [hu]; grind
  refine ⟨algebra rb rc rd t z1 z2 z4,?_⟩
  change (W.A a q:Rat)*(2*rd^2-2) = 8*(W.S q:Rat)
  rw [z4]
  have A0 : (W.A a q:Rat)≠0 := by
    have hpos := W.anchor_positive R
    exact fun e => (show W.A a q ≠ 0 by omega) (Rat.intCast_eq_zero_iff.mp e)
  dsimp only [t]
  grind

theorem affine_nondegenerate (W : Oriented n) (R : RecordRoots q a n) :
    W.y R ≠ 0 ∧ W.x R ≠ 2 := by
  have z (j : Fin 5) : (R.root j:Rat) ≠ 0 := fun h =>
    R.root_ne j (Rat.intCast_eq_zero_iff.mp h)
  have yn : W.y R ≠ 0 := by
    unfold y
    have z0 := z W.j0
    have z1 := z W.j1
    have z2 := z W.j2
    have z4 := z W.j4
    grind
  refine ⟨yn,fun ex => ?_⟩
  have h := (W.curve_and_signed_slope R).2
  rw [ex] at h
  have hq := R.positive
  have sn : W.S q ≠ 0 := by
    unfold S
    rcases W.sign with hsign|hsign <;> rw [hsign] <;> omega
  have sq : (W.S q:Rat) ≠ 0 := fun e => sn (Rat.intCast_eq_zero_iff.mp e)
  grind

end Oriented

private theorem fifth_index : ∀ i k l t : Fin 5, i<k → k<l → l<t →
    ∃ f : Fin 5, f≠i ∧ f≠k ∧ f≠l ∧ f≠t := by decide +kernel

/-- A key of 0124 in a width-seven record has scale one. In the
reflected case the rightmost hit, not the leftmost hit, is the anchor. -/
theorem orient_of_key {q a : Int} {n : Fin 5 → Nat} (R : RecordRoots q a n)
    {i k l t : Fin 5} (ik : i<k) (kl : k<l) (lt' : l<t)
    (hkey : key (n k-n i) (n l-n i) (n t-n i)=(1,2,4)) :
    ∃ W : Oriented n, W.fifth = -3 ∨ W.fifth = 5 ∨ W.fifth = 7 := by
  have hki := R.increasing ik
  have hlk := R.increasing kl
  have htl := R.increasing lt'
  have ht := R.at_most7 t
  obtain ⟨g,hg,hh⟩ := key_lift (show n k-n i≤n t-n i by omega)
    (show n l-n i≤n t-n i by omega) (show 0<n t-n i by omega)
  rw [hkey] at hh
  dsimp only at hh
  have gap : n t-n i=g*4 := hh.elim (fun p => p.2.2) (fun p => p.2.2)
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


namespace Residues

def sq (p : Nat) (x : Int) : Bool :=
  (List.range p).any fun r => decide (((r:Int)^2)%(p:Int)=x%(p:Int))

def live (p : Nat) (m A S : Int) : Bool :=
  sq p A && sq p (A+S) && sq p (A+2*S) && sq p (A+4*S) && sq p (A+m*S)

def cut (p : Nat) (m : Int) : Prop :=
  ∀ a s : Fin p, s.val ≠ 0 → live p m a.val s.val = false

theorem cut3 (m : Int) (h : m= -3 ∨ m=5 ∨ m=7) : cut 3 m := by
  rcases h with rfl|rfl|rfl <;> unfold cut <;> decide +kernel
theorem cut5 (m : Int) (h : m= -3 ∨ m=5 ∨ m=7) : cut 5 m := by
  rcases h with rfl|rfl|rfl <;> unfold cut <;> decide +kernel
theorem cut19 (m : Int) (h : m= -3 ∨ m=5 ∨ m=7) : cut 19 m := by
  rcases h with rfl|rfl|rfl <;> unfold cut <;> decide +kernel
theorem cut11_m3 : cut 11 (-3) := by unfold cut; decide +kernel
theorem cut23_m3 : cut 23 (-3) := by unfold cut; decide +kernel
theorem cut7_5 : cut 7 5 := by unfold cut; decide +kernel
theorem cut17_5 : cut 17 5 := by unfold cut; decide +kernel
theorem cut23_5 : cut 23 5 := by unfold cut; decide +kernel
theorem cut13_7 : cut 13 7 := by unfold cut; decide +kernel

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
  rw [Int.add_emod A S (p:Int),cong p A S 2,cong p A S 4,cong p A S m]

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
  obtain ⟨e0,e1,e2,e4,eF⟩ := W.translated_squares R
  have accepted : live p W.fifth A S = true := by
    unfold live
    rw [sq_of_square hp e0,sq_of_square hp e1,sq_of_square hp e2,sq_of_square hp e4,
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

/-- Three real divisibility conditions on the same positive step in
every remaining context, and the extra local conditions by offset. -/
theorem constraints {q a : Int} {n : Fin 5 → Nat} (W : Oriented n) (R : RecordRoots q a n) :
    (3:Int)∣q ∧ (5:Int)∣q ∧ (19:Int)∣q ∧
    (W.fifth= -3 → (11:Int)∣q ∧ (23:Int)∣q) ∧
    (W.fifth=5 → (7:Int)∣q ∧ (17:Int)∣q ∧ (23:Int)∣q) ∧
    (W.fifth=7 → (13:Int)∣q) := by
  have casesF := W.only_three_fifth R
  refine ⟨step_dvd_of_cut W R (by decide) (cut3 _ casesF),
    step_dvd_of_cut W R (by decide) (cut5 _ casesF),
    step_dvd_of_cut W R (by decide) (cut19 _ casesF),?_,?_,?_⟩
  · intro e
    exact ⟨step_dvd_of_cut W R (by decide) (e ▸ cut11_m3),
      step_dvd_of_cut W R (by decide) (e ▸ cut23_m3)⟩
  · intro e
    exact ⟨step_dvd_of_cut W R (by decide) (e ▸ cut7_5),
      step_dvd_of_cut W R (by decide) (e ▸ cut17_5),
      step_dvd_of_cut W R (by decide) (e ▸ cut23_5)⟩
  · intro e
    exact step_dvd_of_cut W R (by decide) (e ▸ cut13_7)

end Residues

end StrongRudin.Quartet.Pilot0124

#print axioms StrongRudin.Quartet.Pilot0124.RecordRoots.root_ne
#print axioms StrongRudin.Quartet.Pilot0124.Oriented.admissible_fifth
#print axioms StrongRudin.Quartet.Pilot0124.Oriented.translated_squares
#print axioms StrongRudin.Quartet.Pilot0124.Oriented.anchor_positive
#print axioms StrongRudin.Quartet.Pilot0124.Oriented.anchor_coprime
#print axioms StrongRudin.Quartet.Pilot0124.orient_of_key

#print axioms StrongRudin.Quartet.Pilot0124.Oriented.curve_and_signed_slope
#print axioms StrongRudin.Quartet.Pilot0124.Oriented.affine_nondegenerate
#print axioms StrongRudin.Quartet.Pilot0124.Oriented.only_three_fifth
#print axioms StrongRudin.Quartet.Pilot0124.Residues.constraints

namespace StrongRudin.Quartet.Pilot0124.RecordExtras

/-- The anchor and affine point used in the positive control are exact,
while its fifth hit at 11 lies outside the record window. -/
theorem real_affine_control :
    let x : Rat := 2*(23/7)^2
    let y : Rat := 8*(13/7)*(17/7)*(23/7)
    y^2=x*(x+2)*(x+6) ∧ 49*(x-2)=8*120 ∧ x≠2 ∧ (7:Nat)<11 := by
  decide +kernel

end StrongRudin.Quartet.Pilot0124.RecordExtras

#print axioms StrongRudin.Quartet.Pilot0124.RecordExtras.real_affine_control
