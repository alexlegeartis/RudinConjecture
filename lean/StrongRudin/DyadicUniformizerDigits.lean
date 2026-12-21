import StrongRudin.DyadicActualRatioTower
import Mathlib.Algebra.BigOperators.Fin

namespace StrongRudin.Numeric

/-- If the unramified ring surjects onto the residue of the ramified ring,
every integral element has a finite uniformizer-digit expansion, with the
remainder exactly divisible by the chosen power. -/
theorem uniformizer_digit_expansion
    {A B : Type*} [CommRing A] [CommRing B] (j : A →+* B) (π : B)
    (lift : ∀ x : B, ∃ a : A, x - j a ∈ Ideal.span {π}) :
    ∀ (n : ℕ) (x : B), ∃ (c : Fin n → A) (r : B),
      x = (∑ i : Fin n, j (c i) * π^i.val) + π^n*r := by
  intro n
  induction n with
  | zero =>
    intro x
    exact ⟨Fin.elim0,x,by simp⟩
  | succ n ih =>
    intro x
    obtain ⟨a,ha⟩ := lift x
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp ha
    obtain ⟨c,r,hr⟩ := ih b
    refine ⟨Fin.cons a c,r,?_⟩
    have H : x = j a + π*b := by
      linear_combination hb
    rw [H,hr,Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ,Fin.val_zero,Fin.val_succ,pow_zero,mul_one,pow_succ,
      mul_add,Finset.mul_sum]
    ring_nf

/-- A block of size e can always be reused: if π^e is divisible by
the image of the base uniformizer w, the same first e powers
approximate every integral element modulo w^N, for every N. -/
theorem uniformizer_block_expansion
    {A B : Type*} [CommRing A] [CommRing B] (j : A →+* B) (π : B)
    (lift : ∀ x : B, ∃ a : A, x - j a ∈ Ideal.span {π})
    (e : ℕ) (w : A) (u : B) (he : π^e=j w*u) :
    ∀ (N : ℕ) (x : B), ∃ (c : Fin e → A) (r : B),
      x = (∑ i : Fin e, j (c i) * π^i.val) + (j w)^N*r := by
  intro N
  induction N with
  | zero =>
    intro x
    exact ⟨fun _ => 0,x,by simp⟩
  | succ N ih =>
    intro x
    obtain ⟨c,b,hb⟩ := uniformizer_digit_expansion j π lift e x
    obtain ⟨c',r,hr⟩ := ih (u*b)
    refine ⟨fun i => c i + w*c' i,r,?_⟩
    calc
      x = (∑ i : Fin e, j (c i) * π^i.val) + j w*(u*b) := by
        rw [hb,he,mul_assoc]
      _ = (∑ i : Fin e, j (c i + w*c' i) * π^i.val) + (j w)^(N+1)*r := by
        rw [hr]
        simp only [map_add,map_mul,add_mul,mul_add,Finset.sum_add_distrib,Finset.mul_sum,
          pow_succ]
        have eq (i : Fin e) : j w * (j (c' i)*π^i.val) = j w * j (c' i) * π^i.val :=
          (mul_assoc _ _ _).symm
        simp_rw [eq]
        ring

#print axioms StrongRudin.Numeric.uniformizer_digit_expansion
#print axioms StrongRudin.Numeric.uniformizer_block_expansion

end StrongRudin.Numeric
