import Lean

namespace StrongRudin.TameEisensteinOrder

/-- In the extension normalization, a positive base order contributes at
least e, regardless of the integral multiplier and the monomial exponent. -/
theorem lower_term_order {e c m j : Nat} (hc : 0 < c) :
    e ≤ e * c + m + j := by
  have h : e ≤ e * c := by
    simpa using Nat.mul_le_mul_left e (show 1 ≤ c by omega)
  omega

/-- The tame leading derivative factor has order zero, and normalized
uniformizer order is one. Its derivative monomial has order e-1. -/
theorem leading_term_order {e : Nat} (he : 0 < e) :
    0 + (e - 1) < e := by omega

/-- Only the additive filtration of integral uniformizer powers is used
to rule out cancellation. Membership in level k means valuation at least k;
this formulation also covers zero, without assigning it a finite order. -/
structure Filtration (A : Type) where
  mem : Nat → A → Prop
  zero : A
  add : A → A → A
  sub : A → A → A
  zero_mem : ∀ k, mem k zero
  mono : ∀ {k l x}, k ≤ l → mem l x → mem k x
  add_mem : ∀ {k x y}, mem k x → mem k y → mem k (add x y)
  sub_mem : ∀ {k x y}, mem k x → mem k y → mem k (sub x y)
  add_sub_cancel : ∀ x y, sub (add x y) y = x

def tailSum {A : Type} (F : Filtration A) : List A → A
  | [] => F.zero
  | x :: xs => F.add x (tailSum F xs)

theorem tail_mem {A : Type} (F : Filtration A) (k : Nat)
    (xs : List A) (h : ∀ x ∈ xs, F.mem k x) :
    F.mem k (tailSum F xs) := by
  induction xs with
  | nil => exact F.zero_mem k
  | cons x xs ih =>
      exact F.add_mem (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

/-- If the leading term has order e−1 and every remaining term has order
at least e, the evaluated derivative has order exactly e−1. -/
theorem derivative_exact {A : Type} (F : Filtration A) {e : Nat} (he : 0 < e)
    (lead : A) (lower : List A)
    (hl : F.mem (e-1) lead) (hn : ¬F.mem e lead)
    (h : ∀ x ∈ lower, ∃ c m j : Nat, 0 < c ∧ F.mem (e*c+m+j) x) :
    F.mem (e-1) (F.add lead (tailSum F lower)) ∧
      ¬F.mem e (F.add lead (tailSum F lower)) := by
  have ht : F.mem e (tailSum F lower) := tail_mem F e lower (by
    intro x hx
    obtain ⟨c,m,j,hc,hm⟩ := h x hx
    exact F.mono (lower_term_order hc) hm)
  have hlt := leading_term_order he
  refine ⟨F.add_mem hl (F.mono (by omega) ht), ?_⟩
  intro hs
  apply hn
  rw [← F.add_sub_cancel lead (tailSum F lower)]
  exact F.sub_mem hs ht

end StrongRudin.TameEisensteinOrder
