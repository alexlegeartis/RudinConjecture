import StrongRudin.Pilot01211Finite
namespace StrongRudin.Quartet.Pilot01211.Finite

/-- All possible exceptional divisors of the actual three differences
of the 01211 model are supported on the four unsigned columns. -/
theorem pilotExceptionalDivisorCore (p : Int)
    (primeMul : ∀ a b : Int, p ∣ a*b → p ∣ a ∨ p ∣ b)
    (h : p ∣ (9: Int)*20*(20-9)) :
    p ∣ (2:Int) ∨ p ∣ (3:Int) ∨ p ∣ (5:Int) ∨ p ∣ (11:Int) := by
  have h' : p ∣ (2:Int)*(2*(3*(3*(5*11)))) := by exact h
  rcases primeMul _ _ h' with h₂ | h₁
  · exact Or.inl h₂
  rcases primeMul _ _ h₁ with h₂ | h₁
  · exact Or.inl h₂
  rcases primeMul _ _ h₁ with h₃ | h₁
  · exact Or.inr (Or.inl h₃)
  rcases primeMul _ _ h₁ with h₃ | h₁
  · exact Or.inr (Or.inl h₃)
  exact Or.inr (Or.inr (primeMul _ _ h₁))

private theorem parityMaskCons (p : Int) (ps : List Int) (m : Int)
    (k : Nat) (hm : m ∈ masks ps) :
    p^(k%2)*m ∈ masks (p::ps) := by
  have hk : k%2=0 ∨ k%2=1 := by omega
  rcases hk with h | h
  · simp only [masks,h,Int.pow_zero,Int.one_mul]
    exact List.mem_append.mpr (Or.inl hm)
  · simp only [masks,h,Int.pow_one]
    exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨m,hm,rfl⟩))

/-- Exact membership in the existing finite mask list for the parity
exponents, including -1 as the separate sign column. -/
theorem pilotParityMaskMemCore (s a b c d : Nat) :
    (-1:Int)^(s%2)*(2^(a%2)*(3^(b%2)*(5^(c%2)*(11^(d%2)*1)))) ∈ support := by
  unfold support
  apply parityMaskCons (-1) [2,3,5,11] _ s
  apply parityMaskCons 2 [3,5,11] _ a
  apply parityMaskCons 3 [5,11] _ b
  apply parityMaskCons 5 [11] _ c
  apply parityMaskCons 11 [] _ d
  decide

private theorem parityPowerCore (p : Int) (k : Nat) :
    p^k = p^(k%2)*(p^(k/2))^2 := by
  rw [← Int.pow_mul, ← Int.pow_add]
  congr 1
  omega

/-- Once the outside factors have even orders and are collected into z²,
the full integer is a listed mask times an integer square. -/
theorem pilotMaskFromFactorizationCore (s a b c d : Nat) (X z : Int)
    (hX : X = (-1)^s*(2^a*(3^b*(5^c*(11^d*z^2))))) :
    ∃ m ∈ support, ∃ y : Int, X=m*y^2 := by
  refine ⟨_,pilotParityMaskMemCore s a b c d,
    (-1)^(s/2)*2^(a/2)*3^(b/2)*5^(c/2)*11^(d/2)*z,?_⟩
  rw [hX,parityPowerCore (-1) s,parityPowerCore 2 a,parityPowerCore 3 b,
    parityPowerCore 5 c,parityPowerCore 11 d]
  simp only [Int.mul_pow, Int.mul_one]
  ac_rfl

#print axioms pilotMaskFromFactorizationCore
#print axioms pilotExceptionalDivisorCore
#print axioms pilotParityMaskMemCore
end StrongRudin.Quartet.Pilot01211.Finite

