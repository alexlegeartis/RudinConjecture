import Lean

namespace StrongRudin.Symmetric358
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

def sgn (s : Bool) : Int := if s then -1 else 1
def two (a : Bool) : Int := if a then 2 else 1
def three (b : Bool) : Int := if b then 3 else 1
def five (c : Bool) : Int := if c then 5 else 1

private theorem residues3 :
    ∀ (s a b c : Bool) (u v w n : Fin 3),
    (two a*(v.val:Int)^2-five c*(u.val:Int)^2)%3=0 →
    (two a*five c*(w.val:Int)^2-sgn s*three b*five c*(u.val:Int)^2-25*(n.val:Int)^2)%3=0 →
    (u.val=0 → n.val≠0) → a=c :=
  by decide +kernel

private theorem residues5 :
    ∀ (s a b c : Bool) (u v w n : Fin 5),
    (two a*(w.val:Int)^2-sgn s*three b*(u.val:Int)^2)%5=0 →
    (sgn s*two a*three b*(v.val:Int)^2-sgn s*three b*five c*(u.val:Int)^2-9*(n.val:Int)^2)%5=0 →
    (u.val=0 → n.val≠0) → a=b :=
  by decide +kernel

private def residue (p : Nat) (pos : 0<p) (x : Int) : Fin p :=
  ⟨(x%(p:Int)).toNat, by
    have h := Int.emod_lt_of_pos x (by omega : 0<(p:Int))
    omega⟩

private theorem cast_residue {p : Nat} (pos : 0<p) (x : Int) :
    ((residue p pos x).val:Int) = x%(p:Int) := by
  change (((x%(p:Int)).toNat):Int) = x%(p:Int)
  rw [Int.ofNat_toNat,Int.max_eq_left (Int.emod_nonneg _ (by omega))]

private theorem residue_nz {p : Nat} (pos : 0<p) {u n : Int}
    (cop : u%(p:Int)=0 → n%(p:Int)≠0) :
    (residue p pos u).val=0 → (residue p pos n).val≠0 := by
  intro hu hn
  have a := cast_residue pos u
  have b := cast_residue pos n
  rw [hu] at a
  rw [hn] at b
  apply cop (by omega : u%(p:Int)=0)
  omega

private theorem sq_rem (u p : Int) : ((u%p)^2)%p = u^2%p := by
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul]
  exact (Int.mul_emod u u p).symm

private theorem mul_sq_rem (a u p : Int) :
    (a*(u%p)^2)%p = (a*u^2)%p := by
  rw [Int.mul_emod a ((u%p)^2) p,Int.mul_emod a (u^2) p,sq_rem]

private theorem bin_rem (a b u v p : Int) :
    (a*(u%p)^2-b*(v%p)^2)%p = (a*u^2-b*v^2)%p := by
  rw [Int.sub_emod (a*(u%p)^2) (b*(v%p)^2) p,
    Int.sub_emod (a*u^2) (b*v^2) p,mul_sq_rem,mul_sq_rem]

private theorem trin_rem (a b d u v n p : Int) :
    (a*(u%p)^2-b*(v%p)^2-d*(n%p)^2)%p = (a*u^2-b*v^2-d*n^2)%p := by
  rw [Int.sub_emod (a*(u%p)^2-b*(v%p)^2) (d*(n%p)^2) p,
    Int.sub_emod (a*u^2-b*v^2) (d*n^2) p,bin_rem,mul_sq_rem]

/-- Same two local equations as for the signed squareclasses on
(y^2=x(x+9)(x+25)). No assertion about elliptic rank is used here. -/
theorem exponents_equal {s a b c : Bool} {u v w n : Int}
    (eq1 : sgn s*two a*three b*v^2=sgn s*three b*five c*u^2+9*n^2)
    (eq2 : two a*five c*w^2=sgn s*three b*five c*u^2+25*n^2)
    (cop3 : u%3=0 → n%3≠0) (cop5 : u%5=0 → n%5≠0) :
    a=b ∧ a=c := by
  have cut3 : (two a*v^2-five c*u^2)%3=0 := by
    cases s <;> cases a <;> cases b <;> cases c <;>
      simp [sgn,two,three,five] at eq1 ⊢ <;> omega
  have cut5 : (two a*w^2-sgn s*three b*u^2)%5=0 := by
    cases s <;> cases a <;> cases b <;> cases c <;>
      simp [sgn,two,three,five] at eq2 ⊢ <;> omega
  refine ⟨?_,?_⟩
  · apply residues5 s a b c (residue 5 (by decide) u) (residue 5 (by decide) v)
      (residue 5 (by decide) w) (residue 5 (by decide) n)
    · simp only [cast_residue]
      exact (bin_rem (two a) (sgn s*three b) w u 5).trans cut5
    · simp only [cast_residue]
      exact (trin_rem (sgn s*two a*three b) (sgn s*three b*five c) 9 v u n 5).trans (by rw [eq1]; omega)
    · exact residue_nz (by decide) cop5
  · apply residues3 s a b c (residue 3 (by decide) u) (residue 3 (by decide) v)
      (residue 3 (by decide) w) (residue 3 (by decide) n)
    · simp only [cast_residue]
      exact (bin_rem (two a) (five c) v u 3).trans cut3
    · simp only [cast_residue]
      exact (trin_rem (two a*five c) (sgn s*three b*five c) 25 w u n 3).trans (by rw [eq2]; omega)
    · exact residue_nz (by decide) cop3

def fiberCounts (p : Nat) : List Nat :=
  (List.range p).map (fun x =>
    ((List.range p).filter (fun y => y*y%p == (x*(x+9)*(x+25))%p)).length)

theorem good_fiber_counts :
    fiberCounts 7=[1,2,0,1,0,1,2] ∧
    fiberCounts 11=[1,0,1,0,2,0,0,2,1,0,0] := by decide +kernel

theorem eight_affine_plus_infinity :
    (fiberCounts 7).sum+1=8 ∧ (fiberCounts 11).sum+1=8 := by decide +kernel

/-- Exact homogeneous conversion of the four square hits to the
split cubic; Z nonzero makes x=X/Z² and y=Y/Z³. -/
theorem point_of_quartet {A q r0 r3 r5 r8 : Int}
    (e0 : r0^2=A) (e3 : r3^2=A+3*q) (e5 : r5^2=A+5*q) (e8 : r8^2=A+8*q) :
    (120*r3*r5*r8)^2 = (15*r8^2)*(15*r8^2+9*r0^2)*(15*r8^2+25*r0^2) := by
  have h1 : 15*r8^2+9*r0^2=24*r5^2 := by rw [e8,e0,e5]; omega
  have h2 : 15*r8^2+25*r0^2=40*r3^2 := by rw [e8,e0,e3]; omega
  rw [h1,h2]
  grind

/-- Exact remaining elliptic bridge. It is proved mathematically by
rank 0 and torsion, not claimed as a kernel fact in this module. -/
def PositiveClassifier : Prop :=
  ∀ X Y Z : Int, 0<X → Z≠0 → Y^2=X*(X+9*Z^2)*(X+25*Z^2) → X=15*Z^2

theorem no_quartet_of_classifier (ec : PositiveClassifier)
    {A q r0 r3 r5 r8 : Int} (q0 : q≠0) (pos0 : 0<A) (pos8 : 0<A+8*q)
    (e0 : r0^2=A) (e3 : r3^2=A+3*q) (e5 : r5^2=A+5*q) (e8 : r8^2=A+8*q) : False := by
  have h := ec (15*r8^2) (120*r3*r5*r8) r0 (by omega)
    (by intro r; rw [r] at e0; simp at e0; omega)
    (point_of_quartet e0 e3 e5 e8)
  rw [e8,e0] at h
  omega

theorem no_actual_342_345_347_350_of_classifier (ec : PositiveClassifier)
    {A q r0 r3 r5 r8 : Int} (q0 : q≠0) (pos0 : 0<A+342*q) (pos8 : 0<A+350*q)
    (e0 : r0^2=A+342*q) (e3 : r3^2=A+345*q)
    (e5 : r5^2=A+347*q) (e8 : r8^2=A+350*q) : False := by
  apply no_quartet_of_classifier ec (r3:=r3) (r5:=r5) (r8:=r8) q0 pos0 (by omega) e0
  · omega
  · omega
  · omega

end StrongRudin.Symmetric358

#print axioms StrongRudin.Symmetric358.exponents_equal
#print axioms StrongRudin.Symmetric358.good_fiber_counts
#print axioms StrongRudin.Symmetric358.eight_affine_plus_infinity
#print axioms StrongRudin.Symmetric358.no_actual_342_345_347_350_of_classifier

