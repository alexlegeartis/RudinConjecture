import StrongRudin.LocalPairs
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace StrongRudin.Quartet.Residues

/-- For a nonzero integral p-multiple x, the complementary rational
factor 1-x has order zero and its unit residue is literally the square 1. -/
theorem oddIntegralSteinbergComplement (p : ℕ) [Fact p.Prime]
    (n : ℤ) :
    padicValRat p ((1 - (p:ℤ)*n : ℤ) : ℚ) = 0 ∧
      ((1 - (p:ℤ)*n : ℤ) : ZMod p) = (1 : ZMod p)^2 := by
  have hres : ((1 - (p:ℤ)*n : ℤ) : ZMod p) = 1 := by simp
  have hdiv : ¬ (p:ℤ) ∣ 1-(p:ℤ)*n := by
    intro h
    obtain ⟨m, hm⟩ := h
    have hh := congrArg (fun a : ℤ => (a : ZMod p)) hm
    rw [hres] at hh
    simp at hh
  constructor
  · rw [padicValRat.of_int]
    have h := padicValInt_dvd_iff (p:=p) 1 (1-(p:ℤ)*n)
    have hlt : ¬ 1 ≤ padicValInt p (1-(p:ℤ)*n) := by
      intro hle
      apply hdiv
      simpa using h.mpr (Or.inr hle)
    have hz : padicValInt p (1-(p:ℤ)*n) = 0 := by omega
    rw [hz, Nat.cast_zero]
  · simp [hres]

theorem oddIntegralSteinbergPairZero (p : ℕ) [Fact p.Prime]
    (n : ℤ) (f a t : ℕ) :
    let y : ℤ := 1-(p:ℤ)*n
    padicValRat p (y:ℚ) = 0 ∧ (y:ZMod p) = (1:ZMod p)^2 ∧
    oddPair f a t 0 0 = 0 := by
  obtain ⟨h₁,h₂⟩ := oddIntegralSteinbergComplement p n
  exact ⟨h₁,h₂,by simp [oddPair]⟩

#print axioms oddIntegralSteinbergPairZero
#print axioms oddIntegralSteinbergComplement
end StrongRudin.Quartet.Residues
