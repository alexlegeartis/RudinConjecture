import StrongRudin.Pilot01211Core
import Std
namespace StrongRudin.Quartet.Pilot01211.ModBridge
def EqM (p a b : Int) : Prop := a % p = b % p
theorem ea {p a b c d : Int} (h : EqM p a b) (j : EqM p c d) : EqM p (a+c) (b+d) := by
  unfold EqM at *
  rw [Int.add_emod a c,Int.add_emod b d,h,j]
theorem es {p a b c d : Int} (h : EqM p a b) (j : EqM p c d) : EqM p (a-c) (b-d) := by
  unfold EqM at *
  rw [Int.sub_emod a c,Int.sub_emod b d,h,j]
theorem em {p a b c d : Int} (h : EqM p a b) (j : EqM p c d) : EqM p (a*c) (b*d) := by
  unfold EqM at *
  rw [Int.mul_emod a c,Int.mul_emod b d,h,j]
theorem ep {p a b : Int} (h : EqM p a b) (n : Nat) : EqM p (a^n) (b^n) := by
  induction n with
  | zero => simp only [Int.pow_zero,EqM]
  | succ n ih => simpa only [Int.pow_succ] using em ih h

def P (p : Int) (a b : Int × Int) : Prop := EqM p a.1 b.1 ∧ EqM p a.2 b.2
def dbl (a : Int × Int) : Int × Int :=
  let (x,z) := a
  ((x^2-180*z^2)^2,4*x*z*(x+9*z)*(x+20*z))
def adj (a b : Int × Int) : Int × Int :=
  let (x,z) := a
  let (y,w) := b
  ((x*y-180*z*w)^2,2*(x*w-y*z)^2)
theorem dbl_congr {p : Int} {a b : Int × Int} (h : P p a b) : P p (dbl a) (dbl b) := by
  rcases a with ⟨x,z⟩
  rcases b with ⟨y,w⟩
  obtain ⟨hx,hz⟩ := h
  exact ⟨ep (es (ep hx 2) (em rfl (ep hz 2))) 2,
    em (em (em (em rfl hx) hz) (ea hx (em rfl hz))) (ea hx (em rfl hz))⟩
theorem adj_congr {p : Int} {a b c d : Int × Int} (h : P p a b) (j : P p c d) :
    P p (adj a c) (adj b d) := by
  rcases a with ⟨x,z⟩
  rcases b with ⟨y,w⟩
  rcases c with ⟨u,v⟩
  rcases d with ⟨s,t⟩
  exact ⟨ep (es (em h.1 j.1) (em (em rfl h.2) j.2)) 2,
    em rfl (ep (es (em h.1 j.2) (em j.1 h.2)) 2)⟩

def reduce (p : Int) (a : Int × Int) : Int × Int := (a.1 % p,a.2 % p)
theorem reduce_congr {p : Int} {a b : Int × Int} (h : P p a b) : P p (reduce p a) b := by
  exact ⟨by simpa only [EqM,reduce,Int.emod_emod] using h.1,
    by simpa only [EqM,reduce,Int.emod_emod] using h.2⟩

def V (n : Nat) : Int × Int :=
  if n ≤ 1 then (2,1)
  else if n%2=0 then dbl (V (n/2))
  else adj (V (n/2)) (V (n/2+1))
termination_by n
decreasing_by all_goals omega

def W (p : Int) (n : Nat) : Int × Int :=
  if n ≤ 1 then reduce p (2,1)
  else if n%2=0 then reduce p (dbl (W p (n/2)))
  else reduce p (adj (W p (n/2)) (W p (n/2+1)))
termination_by n
decreasing_by all_goals omega

theorem W_eqmod_V (p : Int) (n : Nat) : P p (W p n) (V n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [W.eq_def,V.eq_def]
    split
    · exact reduce_congr ⟨rfl,rfl⟩
    · split
      · exact reduce_congr (dbl_congr (ih _ (by omega)))
      · exact reduce_congr (adj_congr (ih _ (by omega)) (ih _ (by omega)))

theorem tested_slope_transfers (p : Int) (m : Nat) (r : Int)
    (h : EqM p ((W p m).1-2*(W p m).2) (22*(W p m).2*r)) :
    EqM p ((V m).1-2*(V m).2) (22*(V m).2*r) := by
  have pair := W_eqmod_V p m
  have lhs := es pair.1 (em rfl pair.2 : EqM p (2*(W p m).2) (2*(V m).2))
  have rhs : EqM p (22*(W p m).2*r) (22*(V m).2*r) :=
    em (em rfl pair.2) rfl
  exact lhs.symm.trans (h.trans rhs)

#print axioms tested_slope_transfers
#print axioms W_eqmod_V
end StrongRudin.Quartet.Pilot01211.ModBridge

namespace StrongRudin.Quartet.Pilot01211.ModBridge

def lift (q : Nat × Nat) : Int × Int := (q.1,q.2)

private theorem lift_mod (p : Nat) {I : Int} (h : 0≤I) :
    EqM p (Int.ofNat (I.natAbs % p)) I := by
  change (((I.natAbs % p:Nat):Int) % (p:Int)) = I % (p:Int)
  rw [Int.natCast_emod,Int.natAbs_of_nonneg h,Int.emod_emod]

private theorem dbl_of_nat (p : Nat) (a : Nat × Nat) :
    P p (lift (Core.dbl a p)) (dbl (lift a)) := by
  rcases a with ⟨x,z⟩
  constructor
  · exact lift_mod p (Int.sq_nonneg _)
  · apply lift_mod
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg
      (Int.mul_nonneg (by decide : (0:Int) ≤ 4) (by omega : (0:Int)≤x))
      (by omega : (0:Int)≤z)) (by omega : 0≤(x:Int)+9*z))
      (by omega : 0≤(x:Int)+20*z)

private theorem adj_of_nat (p : Nat) (a b : Nat × Nat) :
    P p (lift (Core.adj a b p)) (adj (lift a) (lift b)) := by
  rcases a with ⟨x,z⟩
  rcases b with ⟨y,w⟩
  constructor
  · exact lift_mod p (Int.sq_nonneg _)
  · exact lift_mod p (Int.mul_nonneg (by decide : (0:Int)≤2) (Int.sq_nonneg _))

private theorem pair_trans {p : Int} {a b c : Int × Int}
    (h : P p a b) (j : P p b c) : P p a c :=
  ⟨h.1.trans j.1,h.2.trans j.2⟩

/-- The Nat implementation used by the numerical certificates gives
exactly the same residues as the unreduced integer recurrence. -/
theorem nat_value_eqmod_V (p m : Nat) : P p (lift (Core.value p m)) (V m) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [Core.value.eq_def,V.eq_def]
    split
    · exact ⟨rfl,rfl⟩
    · split
      · exact pair_trans (dbl_of_nat _ _) (dbl_congr (ih _ (by omega)))
      · exact pair_trans (adj_of_nat _ _ _) (adj_congr (ih _ (by omega)) (ih _ (by omega)))

/-- A checked modular row supplies a nonzero modulus, an invertible
reduced denominator, and the unreduced signed slope congruence. The
statement does not yet identify the project-wide ZMod verifier. -/
theorem checked_test_unreduced (m p r : Nat) (test : Core.valid m (p,r)=true) :
    0<p ∧ Nat.gcd (22*(Core.value p m).2) p=1 ∧
      EqM p ((V m).1-2*(V m).2) (22*(V m).2*r) := by
  simp only [Core.valid,decide_eq_true_eq] at test
  refine ⟨test.1,test.2.1,?_⟩
  have pair := nat_value_eqmod_V p m
  have lhs := es pair.1 (em rfl pair.2 :
    EqM p (2*(lift (Core.value p m)).2) (2*(V m).2))
  have rhs : EqM p (22*(lift (Core.value p m)).2*r) (22*(V m).2*r) :=
    em (em rfl pair.2) rfl
  have hz : EqM p ((lift (Core.value p m)).1-2*(lift (Core.value p m)).2)
      (22*(lift (Core.value p m)).2*r) := by
    have cast22 : ((22:Nat):Int) = 22 := rfl
    simpa only [lift,EqM,Int.natCast_mul,cast22] using test.2.2
  exact lhs.symm.trans (hz.trans rhs)

theorem V_nonneg (n : Nat) : 0 ≤ (V n).1 ∧ 0 ≤ (V n).2 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [V.eq_def]
    split
    · decide
    · split
      · obtain ⟨hx,hz⟩ := ih (n/2) (by omega)
        let X := (V (n/2)).1
        let Z := (V (n/2)).2
        change 0≤(X^2-180*Z^2)^2 ∧ 0≤4*X*Z*(X+9*Z)*(X+20*Z)
        refine ⟨Int.sq_nonneg _,?_⟩
        exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg
          (Int.mul_nonneg (by decide : (0:Int)≤4) hx) hz) (by dsimp [X,Z]; omega))
          (by dsimp [X,Z]; omega)
      · exact ⟨Int.sq_nonneg _,Int.mul_nonneg (by decide : (0:Int)≤2) (Int.sq_nonneg _)⟩

theorem test_denominator_coprime (m p r : Nat) (ht : Core.valid m (p,r)=true) :
    Nat.gcd (22*(V m).2.natAbs) p=1 := by
  have hz : 0≤(V m).2 := (V_nonneg m).2
  have hm := nat_value_eqmod_V p m
  have hmod : EqM p (22*(lift (Core.value p m)).2) (22*(V m).2) := em rfl hm.2
  let z := (Core.value p m).2
  have e : (22*z)%p = (22*(V m).2.natAbs)%p := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,Int.natCast_emod,Int.natCast_mul,Int.natCast_mul,Int.natAbs_of_nonneg hz]
    change EqM p (22*(lift (Core.value p m)).2) (22*(V m).2)
    exact hmod
  have h := (checked_test_unreduced m p r ht).2.1
  rw [Nat.gcd_comm, Nat.gcd_rec p _, ← e, ← Nat.gcd_rec p _, Nat.gcd_comm]
  exact h

/-- Same recursion as the reference sieve's square mask, exposed in
Lean core so the numerical witness needs no finite-set implementation. -/
def referenceSquareMask (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => referenceSquareMask p n ||| 2^(n^2 % p)

theorem squareMask_compatible (p : Nat) : Core.mask p = referenceSquareMask p p := by
  have h (n : Nat) : (List.range n).foldl (fun b i => b ||| (2^(i*i%p))) 0 =
      referenceSquareMask p n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.range_succ,List.foldl_append,ih,referenceSquareMask,Nat.pow_two]
      rfl
  exact h p

end StrongRudin.Quartet.Pilot01211.ModBridge

#print axioms StrongRudin.Quartet.Pilot01211.ModBridge.nat_value_eqmod_V
#print axioms StrongRudin.Quartet.Pilot01211.ModBridge.checked_test_unreduced

#print axioms StrongRudin.Quartet.Pilot01211.ModBridge.test_denominator_coprime

#print axioms StrongRudin.Quartet.Pilot01211.ModBridge.squareMask_compatible
