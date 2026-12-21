import StrongRudin.SmallStepColumns
import StrongRudin.TripleRootBound

namespace StrongRudin.ThreeSignDivisors

open SmallStepColumns

/-- An aligned factor divides all three half gaps. Any other
factor divides at least one because three binary signs cannot be
pairwise different. Pairwise coprimality combines the factors. -/
theorem three_half_gaps {pre rest : List Nat} {u v : Nat}
    (pw : List.Pairwise Nat.Coprime (pre++rest))
    (s0 s1 s2 : Nat → Bool)
    (aligned : ∀ p∈pre, s0 p=s1 p ∧ s1 p=s2 p)
    (pair01 : ∀ p∈pre++rest, s0 p=s1 p → p∣u)
    (pair12 : ∀ p∈pre++rest, s1 p=s2 p → p∣v)
    (pair02 : ∀ p∈pre++rest, s0 p=s2 p → p∣u+v) :
    ((pre++rest).prod*pre.prod^2) ∣ u*v*(u+v) := by
  obtain ⟨pwp,pws,between⟩ := List.pairwise_append.mp pw
  have h1 : pre.prod∣u := prod_dvd pwp (fun p hp =>
    pair01 p (List.mem_append_left _ hp) (aligned p hp).1)
  have h2 : pre.prod∣v := prod_dvd pwp (fun p hp =>
    pair12 p (List.mem_append_left _ hp) (aligned p hp).2)
  have h3 : pre.prod∣u+v := prod_dvd pwp (fun p hp =>
    pair02 p (List.mem_append_left _ hp) ((aligned p hp).1.trans (aligned p hp).2))
  have preD : pre.prod^3∣u*v*(u+v) := by
    have both := Nat.mul_dvd_mul (Nat.mul_dvd_mul h1 h2) h3
    rwa [← show pre.prod^3=(pre.prod*pre.prod)*pre.prod by grind] at both
  have restD : rest.prod∣u*v*(u+v) := by
    apply prod_dvd pws
    intro p hp
    have hm : p∈pre++rest := List.mem_append_right _ hp
    have somePair : s0 p=s1 p ∨ s1 p=s2 p ∨ s0 p=s2 p := by
      cases s0 p <;> cases s1 p <;> cases s2 p <;> decide
    rcases somePair with a|b|c
    · exact Nat.dvd_trans (Nat.dvd_mul_right_of_dvd (pair01 p hm a) _) (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_trans (Nat.dvd_mul_left_of_dvd (pair12 p hm b) _) (Nat.dvd_mul_right _ _)
    · exact Nat.dvd_mul_left_of_dvd (pair02 p hm c) _
  have co : Nat.Coprime pre.prod rest.prod := by
    apply coprime_prod
    intro r hr
    apply Nat.Coprime.symm
    exact coprime_prod (fun q hq => (between q hq r hr).symm)
  have exactD := (co.pow_left 3).mul_dvd_of_dvd_of_dvd preD restD
  rw [List.prod_append,show pre.prod*rest.prod*pre.prod^2=pre.prod^3*rest.prod by grind]
  exact exactD

theorem full_gaps {pre rest : List Nat} {u v : Nat}
    (pw : List.Pairwise Nat.Coprime (pre++rest))
    (s0 s1 s2 : Nat → Bool)
    (aligned : ∀ p∈pre, s0 p=s1 p ∧ s1 p=s2 p)
    (pair01 : ∀ p∈pre++rest, s0 p=s1 p → p∣u)
    (pair12 : ∀ p∈pre++rest, s1 p=s2 p → p∣v)
    (pair02 : ∀ p∈pre++rest, s0 p=s2 p → p∣u+v) :
    (8*((pre++rest).prod:Int)*(pre.prod:Int)^2) ∣
      (2*(u:Int))*(2*(v:Int))*(2*(u:Int)+2*(v:Int)) := by
  obtain ⟨t,ht⟩ := three_half_gaps pw s0 s1 s2 aligned pair01 pair12 pair02
  refine ⟨t,?_⟩
  have e := congrArg (fun n:Nat=>(n:Int)) ht
  simp only [Int.natCast_mul,Int.natCast_add,Int.natCast_pow] at e
  have fact : (2*(u:Int))*(2*(v:Int))*(2*(u:Int)+2*(v:Int)) =
      8*((u:Int)*(v:Int)*((u:Int)+v)) := by grind
  rw [fact,e]
  grind

end StrongRudin.ThreeSignDivisors

#print axioms StrongRudin.ThreeSignDivisors.full_gaps
