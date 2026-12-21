import Lean
namespace StrongRudin.FixedPivot.FontaineSource
attribute [local instance] Lean.Grind.Semiring.natCast

/-- Before theta evaluation, the entire error under changing a bracket is
the original bracket times an integral multiplier, after cancelling xi
only in the sense permitted by the square-zero quotient. -/
theorem tameBracketChangeCore {H : Type} [Lean.Grind.CommRing H]
    (L b b' ξ w w' g h : H)
    (repr : L=b+ξ*w) (repr' : L=b'+ξ*w')
    (ratio : b'=b*g) (ratioOne : g=1+ξ*h) :
    ξ*(w-w')=ξ*(b*h) := by
  grind

/-- If θ cannot cancel ξ literally, equality of θ-images after multiplying
by ξ suffices. This makes the evaluated error visibly a multiple of θ(b). -/
theorem tameBracketChangeEvaluationCore
    {H R : Type} [Lean.Grind.CommRing H] [Lean.Grind.CommRing R]
    (θ : H → R) (θmul : ∀ a b, θ (a*b)=θ a*θ b)
    (θsub : ∀ a b, θ (a-b)=θ a-θ b)
    (L b b' ξ w w' g h : H)
    (cancel : ∀ a b, ξ*a=ξ*b → θ a=θ b)
    (repr : L=b+ξ*w) (repr' : L=b'+ξ*w')
    (ratio : b'=b*g) (ratioOne : g=1+ξ*h) :
    θ w-θ w' = θ b*θ h := by
  rw [← θsub,← θmul]
  exact cancel _ _ (tameBracketChangeCore L b b' ξ w w' g h repr repr' ratio ratioOne)

/-- Actual nilpotent binomial identity, without dividing by the exponent. -/
theorem tamePowerLiftCore {H : Type} [Lean.Grind.CommRing H]
    (b ξ d : H) (sq : ξ*ξ=0) (n : Nat) :
    (b+ξ*d)^(n+1) = b^(n+1)+ξ*((Nat.cast (n+1) : H)*b^n*d) := by
  induction n with
  | zero =>
    simp only [Lean.Grind.Semiring.pow_succ,Lean.Grind.Semiring.pow_zero,
      Lean.Grind.Semiring.one_mul]
    grind
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ (b+ξ*d), ih,
      Lean.Grind.Semiring.pow_succ b (n+1), Lean.Grind.Semiring.natCast_succ]
    grind

/-- Multiply the uniformizer power by the unit bracket before changing
root system. The changed error is a multiple of the product bracket. -/
theorem tamePowerUnitChangedCore {H : Type} [Lean.Grind.CommRing H]
    (b c ξ d f L b' w g h : H) (n : Nat) (sq : ξ*ξ=0)
    (liftEq : L=(b+ξ*d)^(n+1)*(c+ξ*f))
    (firstEq : L=b'+ξ*w)
    (ratio : b'=b^(n+1)*c*g) (ratioOne : g=1+ξ*h) :
    ξ*(((Nat.cast (n+1) : H)*b^n*d*c+b^(n+1)*f)-w) =
      ξ*((b^(n+1)*c)*h) := by
  have hh := tamePowerLiftCore b ξ d sq n
  rw [hh] at liftEq
  apply tameBracketChangeCore L (b^(n+1)*c) b' ξ _ w g h _ firstEq ratio ratioOne
  rw [liftEq]
  clear hh liftEq firstEq ratio ratioOne
  generalize b^(n+1) = b₁
  generalize b^n = b₀
  grind

end StrongRudin.FixedPivot.FontaineSource
