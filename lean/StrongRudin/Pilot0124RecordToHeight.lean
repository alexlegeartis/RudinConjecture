import StrongRudin.Pilot0124RecordIngress
import StrongRudin.Pilot0124PhysicalHeight

/-! 0124's same five actual roots feed the signed-height sieve.
The actual curve multiplier and its geometric height estimate are
separate inputs. No extra fifth offset or choice of sign is assumed. -/
namespace StrongRudin.Quartet.Pilot0124

set_option exponentiation.threshold 9000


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

private theorem signedBezout {A q e : Int} (hA : 0≤A) (hq : 0≤q)
    (hc : Int.gcd A q=1) (he : e=1 ∨ e= -1) : ∃ b c : Int, b*A+c*(e*q)=1 := by
  let a := A.toNat
  let n := q.toNat
  have eA : (a:Int)=A := Int.toNat_of_nonneg hA
  have eQ : (n:Int)=q := Int.toNat_of_nonneg hq
  have g : Nat.gcd a n=1 := by
    rw [← Int.gcd_natCast_natCast,eA,eQ]
    exact hc
  obtain ⟨b,c,H⟩ := natBezout n a
  rw [g,eA,eQ] at H
  change b*A+c*q=1 at H
  rcases he with rfl|rfl
  · exact ⟨b,c,by simpa only [Int.one_mul] using H⟩
  · exact ⟨b,-c,by grind⟩



namespace Oriented

variable {q a : Int} {n : Fin 5 → Nat}

theorem signed_step_abs (W : Oriented n) : (W.S q).natAbs=q.natAbs := by
  unfold S
  rcases W.sign with h|h
  · simp only [h,Int.one_mul]
  · simp only [h,Int.neg_one_mul,Int.natAbs_neg]

theorem signed_step_ne (W : Oriented n) (R : RecordRoots q a n) : W.S q≠0 := by
  have h := R.positive
  unfold S
  rcases W.sign with e|e <;> rw [e] <;> omega

theorem signed_anchor_bezout (W : Oriented n) (R : RecordRoots q a n) :
    ∃ b c : Int, b*W.A a q+c*W.S q=1 :=
  signedBezout (Int.le_of_lt (W.anchor_positive R)) (Int.le_of_lt R.positive)
    (W.anchor_coprime R) W.sign

theorem fifth_in_sieve (W : Oriented n) (R : RecordRoots q a n) :
    ∃ i : Fin 5, SignedSieve.extra i=W.fifth := by
  rcases W.only_three_fifth R with e|e|e
  · exact ⟨0,e.symm⟩
  · exact ⟨2,e.symm⟩
  · exact ⟨4,e.symm⟩

/-- The actual affine hit has the x-representation of some specified
odd trace entry. This does not assert the geometric height law. -/
structure OddXTrace (W : Oriented n) (R : RecordRoots q a n) (m : Nat) : Prop where
  lower : 3≤m
  odd : m%2=1
  sameX : let u := SignedSieve.entry (SignedSieve.trace 0 106) m
    (u.1:Rat)=W.x R*(u.2:Rat)

/-- This is the geometric input, using the height of the same signed
abscissa. Unlike the geometric input, the physical upper cap on this
height is proved and is not asked of the caller. -/
def GeometricHeightLaw (W : Oriented n) (a q : Int) (m : Nat) : Prop :=
  (m:Int)^2*(3*60-45)≤64*(3*(HeightCap.bitFloor
    (HeightCap.reduce (2*(W.A a q)+8*(W.S q),W.A a q)):Int)+16)

/-- Rational x-representation gives the literal quotient-free trace
equation, valid even without a hypothesis on the trace denominator. -/
theorem OddXTrace.signed_slope {W : Oriented n} {R : RecordRoots q a n} {m : Nat}
    (H : W.OddXTrace R m) :
    let u := SignedSieve.entry (SignedSieve.trace 0 106) m
    W.A a q*(u.1-2*u.2)=(8*u.2)*W.S q := by
  dsimp only
  apply Rat.intCast_inj.mp
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_ofNat]
  have hx := H.sameX
  dsimp only at hx
  rw [hx]
  have s := (W.curve_and_signed_slope R).2
  grind

private theorem positive_root_square (x : Int) :
    (x.natAbs:Int)*(x.natAbs:Int)=x^2 := by
  have h := Int.natAbs_pow_two x
  conv at h => lhs; rw [Int.pow_succ,Int.pow_one]
  exact h

/-- First and second are the oriented slots, so the signed step is
negative exactly in the reflected case. The fifth witness in the
new sieve is the original fifth root, not a re-solved progression. -/
theorem no_record_of_physical_height (W : Oriented n) (R : RecordRoots q a n)
    (qcap : q.natAbs≤2^4000) {m : Nat} (H : W.OddXTrace R m)
    (law : W.GeometricHeightLaw a q m) : False := by
  let r : Int := (R.root W.j0).natAbs
  let s : Int := (R.root W.j1).natAbs
  let t : Int := R.root W.jF
  obtain ⟨i,ei⟩ := W.fifth_in_sieve R
  obtain ⟨e0,e1,_,_,eF⟩ := W.translated_squares R
  have er : r*r=W.A a q := (positive_root_square _).trans e0
  have es : s*s=W.A a q+W.S q := (positive_root_square _).trans e1
  have ht : r*r+(W.S q)*(SignedSieve.extra i)=t*t := by
    rw [er,ei]
    change W.A a q+W.S q*W.fifth = R.root W.jF * R.root W.jF
    rw [Int.pow_succ,Int.pow_one] at eF
    grind
  have hr : 0<r := by
    dsimp [r]
    have h := Int.natAbs_pos.2 (R.root_ne W.j0)
    omega
  have hs : 0≤s := by dsimp [s]; omega
  have cap : (W.S q).natAbs≤2^4000 := by rw [W.signed_step_abs]; exact qcap
  have pair : s*s=r*r+W.S q := by rwa [er]
  obtain ⟨b,c,bez⟩ := W.signed_anchor_bezout R
  apply SignedSieve.record_no_fifth_of_physical_cap m i (r:=r) (s:=s) (t:=t)
    (q:=W.S q) (b:=b) (c:=c) hr hs (W.signed_step_ne R) pair cap H.lower H.odd
  · rw [er]; exact law
  · exact ht
  · rw [er]; exact bez
  · dsimp only; rw [er]; exact H.signed_slope

end Oriented

/-- Max's normalized key now feeds the verified numerical exclusion.
The two remaining geometric obligations concern the same witness. -/
theorem no_0124_key_of_odd_trace_and_height {q a : Int} {n : Fin 5 → Nat}
    (R : RecordRoots q a n) (qcap : q.natAbs≤2^4000)
    {i k l t : Fin 5} (ik : i<k) (kl : k<l) (lt' : l<t)
    (hkey : Search.key (n k-n i) (n l-n i) (n t-n i)=(1,2,4))
    (oddInput : ∀ W : Oriented n, ∃ m, W.OddXTrace R m)
    (heightInput : ∀ (W : Oriented n) (m : Nat), W.OddXTrace R m →
      W.GeometricHeightLaw a q m) : False := by
  obtain ⟨W,_⟩ := orient_of_key R ik kl lt' hkey
  obtain ⟨m,H⟩ := oddInput W
  exact W.no_record_of_physical_height R qcap H (heightInput W m H)

theorem cap_of_positive_record_bound {q : Int} (h0 : 0≤q) (h : q≤(2:Int)^3600) :
    q.natAbs≤2^4000 := by
  have hN : q.natAbs≤2^3600 := by
    have hE := Int.natAbs_of_nonneg h0
    have hC : ((2^3600:Nat):Int)=(2:Int)^3600 := Int.natCast_pow 2 3600
    omega
  exact Nat.le_trans hN (Nat.pow_le_pow_right (by decide : 0<(2:Nat)) (by decide))

end StrongRudin.Quartet.Pilot0124

#print axioms StrongRudin.Quartet.Pilot0124.Oriented.signed_anchor_bezout
#print axioms StrongRudin.Quartet.Pilot0124.Oriented.fifth_in_sieve
#print axioms StrongRudin.Quartet.Pilot0124.Oriented.OddXTrace.signed_slope
#print axioms StrongRudin.Quartet.Pilot0124.Oriented.no_record_of_physical_height
#print axioms StrongRudin.Quartet.Pilot0124.no_0124_key_of_odd_trace_and_height
#print axioms StrongRudin.Quartet.Pilot0124.cap_of_positive_record_bound
