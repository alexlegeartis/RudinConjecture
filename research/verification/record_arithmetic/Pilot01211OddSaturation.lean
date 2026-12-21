import StrongRudin.PilotModBridge
import StrongRudin.Pilot01211Finite
import StrongRudin.Pilot01211OddStep
import StrongRudin.Pilot0124AffineSupport
set_option autoImplicit false
namespace StrongRudin.Quartet.Pilot01211.OddDivisor
open ModBridge OddStep

/-- The non-torsion coefficient modulo two is determined by the first
coordinate class, independently of the rational 2-torsion translate. -/
theorem first_class_parity (A B : Int) (h : (A,B)∈Finite.eightClasses) :
    A%2=0 ↔ (A,B) ∈ ([(2,11),(10,11),(-2,-1),(-10,-1)] : List (Int×Int)) := by
  unfold Finite.eightClasses at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with h|h|h|h|h|h|h|h <;> cases h <;> decide +kernel

def Pm (p : Int) (a b : Hom) : Prop :=
  EqM p a.1 b.1 ∧ EqM p a.2.1 b.2.1 ∧ EqM p a.2.2 b.2.2

private theorem step_cong {p : Int} {a b : Hom} (G : Pm p a b) :
    Pm p (step a.1 a.2.1 a.2.2) (step b.1 b.2.1 b.2.2) := by
  obtain ⟨hx,hy,hz⟩ := G
  have H : EqM p (h a.1 a.2.2) (h b.1 b.2.2) := es hx (em rfl hz)
  have L : EqM p (l a.2.1 a.2.2) (l b.2.1 b.2.2) := es hy (em rfl hz)
  have A := es (em hz (ep L 2)) (em (ea (em (show EqM p 31 31 from rfl) hz) hx) (ep H 2))
  have B := em hz (ep H 2)
  exact ⟨em A H,es (em L (es (em rfl B) A)) (em (em rfl H) B),em B H⟩

def reduce3 (p : Int) (a : Hom) : Hom := (a.1%p,a.2.1%p,a.2.2%p)
def P2 : Hom := (16,-120,1)
def trace (p : Int) : Nat → Hom
  | 0 => reduce3 p P2
  | n+1 => let Q := trace p n; reduce3 p (step Q.1 Q.2.1 Q.2.2)

private theorem red_cong (p : Int) (a : Hom) : Pm p a (reduce3 p a) := by
  unfold Pm EqM reduce3
  simp

theorem trace_sound (p : Int) (n : Nat) : Pm p (run P2 n) (trace p n) := by
  induction n with
  | zero => exact red_cong _ _
  | succ n ih =>
    have H := step_cong ih
    have t := red_cong p (step (trace p n).1 (trace p n).2.1 (trace p n).2.2)
    exact ⟨H.1.trans t.1,H.2.1.trans t.2.1,H.2.2.trans t.2.2⟩

/-- This data needs only the first eight multiples, irrespective of the
larger order of T or the cardinality of the rational group. -/
def casesBeyond3 : List (Nat × Nat × Nat × Nat) :=
  [(5,29,40,8),(7,53,56,8),(11,79,88,8),(13,43,52,4),(17,139,136,8),(19,73,76,4)]

def guard (p : Int) (Q : Hom) : Prop :=
  Q.2.2%p≠0 ∧ Q.1%p≠(2*Q.2.2)%p

def checkData (d : Nat × Nat × Nat × Nat) : Bool :=
  let l := d.1
  let p := d.2.1
  let C := d.2.2.1
  let n := d.2.2.2
  decide (C=l*n ∧ Finite.discriminant%p≠0 ∧ Finite.finiteOrder p=C ∧
    (∀ i : Fin (n-2), (trace (p:Int) i.val).2.2%(p:Int)≠0 ∧
      (trace (p:Int) i.val).1%(p:Int)≠(2*(trace (p:Int) i.val).2.2)%(p:Int)) ∧
    (trace (p:Int) (n-2)).2.2%(p:Int)≠0)

set_option maxRecDepth 24000 in
set_option maxHeartbeats 0 in
theorem bounded_data : casesBeyond3.all checkData=true := by decide +kernel

/-- p=7 is exceptional: the second multiple already reduces to -T. -/
theorem three_anchor_relation_mod7 :
    Finite.finiteOrder 7=12 ∧ Finite.discriminant%7≠0 ∧
    (trace 7 0).1=2 ∧ (trace 7 0).2.1=6 ∧ (trace 7 0).2.2=1 := by decide +kernel

/-- If real reduction and the group law provide the standard identities,
p-divisibility would force the indicated smaller multiple to vanish. -/
theorem order_bound_contradiction {F : Type} (orbitT orbitQ : Nat → F) (z : F)
    {l n C : Nat} (e : C=l*n) (nn : orbitT n≠z)
    (annQ : orbitQ C=z) (division : ∀ m : Nat, orbitT m=orbitQ (l*m)) : False := by
  apply nn
  rw [division,← e]
  exact annQ

#print axioms first_class_parity
#print axioms trace_sound
#print axioms bounded_data
#print axioms three_anchor_relation_mod7
#print axioms order_bound_contradiction

open StrongRudin.Quartet.Pilot0124.AffineSupport

private theorem prime_two_integer (a b : Int) (d : (2:Int)∣a*b) :
    (2:Int)∣a ∨ (2:Int)∣b := by
  by_cases ha : a%2=0
  · exact Or.inl (Int.dvd_of_emod_eq_zero ha)
  · by_cases hb : b%2=0
    · exact Or.inr (Int.dvd_of_emod_eq_zero hb)
    · have e := Int.emod_eq_zero_of_dvd d
      rw [Int.mul_emod] at e
      have h1 : a%2=1 := by omega
      have h2 : b%2=1 := by omega
      rw [h1,h2] at e
      contradiction

private theorem class_order (a b : Int) (mem : (a,b)∈Finite.eightClasses) :
    ExactOrder 2 (if a%2=0 then 1 else 0) a := by
  unfold Finite.eightClasses at mem
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with H|H|H|H|H|H|H|H <;> cases H
  · exact ⟨1,by decide +kernel,by decide +kernel⟩
  · exact ⟨1,by decide +kernel,by decide +kernel⟩
  · exact ⟨5,by decide +kernel,by decide +kernel⟩
  · exact ⟨5,by decide +kernel,by decide +kernel⟩
  · exact ⟨-1,by decide +kernel,by decide +kernel⟩
  · exact ⟨-1,by decide +kernel,by decide +kernel⟩
  · exact ⟨-5,by decide +kernel,by decide +kernel⟩
  · exact ⟨-5,by decide +kernel,by decide +kernel⟩

theorem numerator_detects_anchor_class {a b X r : Int} {k : Nat}
    (mem : (a,b)∈Finite.eightClasses) (rn : r≠0)
    (sq : X=a*(r*r)) (ord : ExactOrder 2 k X) :
    k%2=1 ↔ (a,b)∈([(2,11),(10,11),(-2,-1),(-10,-1)] : List (Int×Int)) := by
  obtain ⟨e,h⟩ := has_order (p:=2) (by decide) rn
  have numOrder := order_mul prime_two_integer (class_order _ _ mem)
    (order_mul prime_two_integer h h)
  rw [← sq] at numOrder
  have eq := order_unique (by decide : (2:Int)≠0) ord numOrder
  rw [← first_class_parity _ _ mem]
  by_cases H : a%2=0
  · simp only [if_pos H] at eq
    exact ⟨fun _ => H,fun _ => by omega⟩
  · simp only [if_neg H] at eq
    exact ⟨fun bad => False.elim (by omega),fun bad => False.elim (H bad)⟩

#print axioms numerator_detects_anchor_class
end StrongRudin.Quartet.Pilot01211.OddDivisor
