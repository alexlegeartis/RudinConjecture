import Lean

namespace StrongRudin.Quartet.Residues

theorem negativeOrderComplementCore (p A B : Int) (n : Nat)
    (hA : A % p ≠ 0) (hB : B % p ≠ 0) :
    let D := p^(n+1)*B
    D % p = 0 ∧ (D-A) % p = (-A) % p ∧
      (D-A) % p ≠ 0 ∧ B % p ≠ 0 := by
  dsimp only
  have hD : (p^(n+1)*B) % p = 0 := by
    rw [Int.pow_succ, Int.mul_emod, Int.mul_emod (p^n) p]
    simp
  have hC : (p^(n+1)*B-A) % p = (-A) % p := by
    rw [Int.sub_eq_add_neg, Int.add_emod, hD, Int.zero_add, Int.emod_emod]
  refine ⟨hD,hC,?_,hB⟩
  rw [hC]
  intro hh
  have he := Int.add_emod A (-A) p
  rw [Int.add_right_neg, Int.zero_emod, hh, Int.add_zero, Int.emod_emod] at he
  exact hA he.symm

#print axioms negativeOrderComplementCore
end StrongRudin.Quartet.Residues
