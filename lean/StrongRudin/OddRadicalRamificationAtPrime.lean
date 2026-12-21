import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Tactic.Ring

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

open Polynomial
namespace StrongRudin

/-- At the selected prime, adjoining a unit radical of invertible exponent is unramified. -/
theorem oddRadicalRamificationAtPrime
    {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [IsDedekindDomain A] [IsDedekindDomain B]
    [Module.IsTorsionFree A B] [Module.Finite A B]
    [IsScalarTower A B (FractionRing B)]
    [FiniteDimensional (FractionRing A) (FractionRing B)]
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    [IsIntegralClosure B A (FractionRing B)]
    (P : Ideal B) [P.IsPrime] (t : B) (a : A) (n : ℕ)
    (hgen : Algebra.adjoin (FractionRing A) {algebraMap B (FractionRing B) t} = ⊤)
    (ha : algebraMap A B a ∉ P) (hn : (n : B) ∉ P)
    (ht : t^n = algebraMap A B a) :
    P.ramificationIdx A = 1 := by
  have htint : IsIntegral A t := IsIntegralClosure.isIntegral A (FractionRing B) t
  let f : A[X] := X^n - C a
  have hf : aeval t f = 0 := by simp [f, ht]
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd htint hf
  have hprod : aeval t (derivative (minpoly A t)) * aeval t g = (n : B) * t^(n-1) := by
    have h := congrArg (fun k : A[X] => aeval t (derivative k)) hg
    have hh : aeval t (minpoly A t) = 0 := minpoly.aeval A t
    simpa [f, derivative_mul, derivative_X_pow, hh, mul_comm] using h.symm
  have htP : t ∉ P := by
    intro h
    have h₁ : Ideal.Quotient.mk P (algebraMap A B a) ≠ 0 :=
      fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hn₀ : n ≠ 0 := by
      intro h
      subst n
      exact hn (by simp)
    have hz : Ideal.Quotient.mk P t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
    apply h₁
    rw [← ht, map_pow, hz, zero_pow hn₀]
  have hd : aeval t (derivative (minpoly A t)) ∉ P := by
    intro h
    have hm := P.mul_mem_right (aeval t g) h
    rw [hprod] at hm
    have hin := ‹P.IsPrime›.mem_or_mem hm
    rcases hin with hcast | hp
    · exact hn hcast
    · exact htP (‹P.IsPrime›.mem_of_pow_mem _ hp)
  have hunr : Algebra.IsUnramifiedAt A P := by
    by_contra hbad
    have hp := (dvd_differentIdeal_iff (A := A) (B := B) (P := P)).mpr hbad
    rw [Ideal.dvd_iff_le] at hp
    exact hd (hp (aeval_derivative_mem_differentIdeal A (FractionRing A) (FractionRing B) t hgen))
  exact Ideal.ramificationIdx_eq_one P A

#print axioms StrongRudin.oddRadicalRamificationAtPrime
end StrongRudin

