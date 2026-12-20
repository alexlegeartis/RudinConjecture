import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Tactic.Ring

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

open Polynomial
namespace StrongRudin

/-- At the selected prime, adjoining a unit radical of invertible exponent is unramified. -/
theorem oddUnitRadicalRamification
    {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [IsDedekindDomain A] [IsDedekindDomain B]
    [Module.IsTorsionFree A B] [Module.Finite A B]
    [IsScalarTower A B (FractionRing B)]
    [FiniteDimensional (FractionRing A) (FractionRing B)]
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    [IsIntegralClosure B A (FractionRing B)]
    (P : Ideal B) [P.IsPrime] (t : B) (a : A) (n : ℕ)
    (hgen : Algebra.adjoin (FractionRing A) {algebraMap B (FractionRing B) t} = ⊤)
    (ha : IsUnit a) (hn : IsUnit (n : A))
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
  have htu : IsUnit t := by
    have hp : IsUnit (t^n) := ht.symm ▸ ha.map (algebraMap A B)
    by_cases hzero : n = 0
    · subst n
      simp at hn
    · obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
      rw [pow_succ'] at hp
      exact isUnit_of_mul_isUnit_left hp
  have hnu : IsUnit (n : B) := by simpa using hn.map (algebraMap A B)
  have hd : IsUnit (aeval t (derivative (minpoly A t))) := by
    exact isUnit_of_mul_isUnit_left (hprod.symm ▸ (hnu.mul (htu.pow _)))
  have htop : differentIdeal A B = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (aeval_derivative_mem_differentIdeal A (FractionRing A) (FractionRing B) t hgen) hd
  have hunr : Algebra.IsUnramifiedAt A P := by
    by_contra hbad
    have hp := (dvd_differentIdeal_iff (A := A) (B := B) (P := P)).mpr hbad
    rw [htop, Ideal.dvd_iff_le, top_le_iff] at hp
    exact Ideal.IsPrime.ne_top ‹P.IsPrime› hp
  exact Ideal.ramificationIdx_eq_one P A

#print axioms StrongRudin.oddUnitRadicalRamification
end StrongRudin

