import StrongRudin.OddRadicalRamificationAtPrime
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

open Polynomial
namespace StrongRudin

/-- Scaling a radical by a nonzero base element leaves the field generator unchanged. -/
theorem radicalScaleAdjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
    (s : K) (hs : s ≠ 0) (t : L) :
    Algebra.adjoin K {algebraMap K L s * t} = Algebra.adjoin K {t} := by
  apply le_antisymm
  · apply Algebra.adjoin_le
    intro x hx
    obtain rfl : x = algebraMap K L s * t := by simpa using hx
    exact Subalgebra.mul_mem _
      (Subalgebra.algebraMap_mem _ _) (Algebra.self_mem_adjoin_singleton _ _)
  · apply Algebra.adjoin_le
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    have h := Subalgebra.mul_mem _
      (Subalgebra.algebraMap_mem (Algebra.adjoin K {algebraMap K L s * t}) s⁻¹)
      (Algebra.self_mem_adjoin_singleton K (algebraMap K L s * t))
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hs, map_one, one_mul] at h
    exact h

theorem oddLocalRadicalRamification
    {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] [IsDedekindDomain A] [IsDedekindDomain B]
    [Module.IsTorsionFree A B] [Module.Finite A B]
    [IsScalarTower A B (FractionRing B)]
    [FiniteDimensional (FractionRing A) (FractionRing B)]
    [Algebra.IsSeparable (FractionRing A) (FractionRing B)]
    [IsIntegralClosure B A (FractionRing B)]
    (v : IsDedekindDomain.HeightOneSpectrum A) (P : Ideal B) [P.IsPrime]
    (hP : P.comap (algebraMap A B) = v.asIdeal)
    (a : FractionRing A) (t : FractionRing B) (n : ℕ)
    (hgen : Algebra.adjoin (FractionRing A) {t} = ⊤)
    (ha : v.valuation (FractionRing A) a = 1)
    (hn : (n : B) ∉ P)
    (ht : t^n = algebraMap (FractionRing A) (FractionRing B) a) :
    P.ramificationIdx A = 1 := by
  let K := FractionRing A
  let L := FractionRing B
  obtain ⟨b,s,hs⟩ := v.exists_primeCompl_mul_eq_of_integer a ha.le
  have hs1 : v.valuation K (algebraMap A K (s : A)) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr s.property
  have hb1 : v.valuation K (algebraMap A K b) = 1 := by
    rw [← hs, map_mul, ha, hs1, mul_one]
  have hs0 : algebraMap A K (s : A) ≠ 0 := by
    intro h
    rw [h, map_zero] at hs1
    exact zero_ne_one hs1
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    exact hn (by simp)
  let c : A := (s : A)^(n-1) * b
  have hc1 : v.valuation K (algebraMap A K c) = 1 := by
    simp only [c, map_mul, map_pow, hs1, hb1, one_pow, mul_one]
  have hcP : algebraMap A B c ∉ P := by
    change c ∉ P.comap (algebraMap A B)
    rw [hP]
    exact v.valuation_eq_one_iff_notMem.mp hc1
  have hpow : (algebraMap K L (algebraMap A K (s : A)) * t)^n = algebraMap A L c := by
    have he : (algebraMap A K (s : A))^n * a = algebraMap A K c := by
      rw [show n = n-1+1 by omega, pow_succ, mul_assoc, mul_comm (algebraMap A K (s : A)) a, hs]
      simp only [c, map_mul, map_pow]
      rfl
    rw [mul_pow, ht, ← map_pow, ← map_mul, he, IsScalarTower.algebraMap_apply A K L]
  have hint : IsIntegral A (algebraMap K L (algebraMap A K (s : A)) * t) := by
    exact IsIntegral.of_pow (Nat.pos_of_ne_zero hn0) (hpow.symm ▸ isIntegral_algebraMap)
  obtain ⟨t',ht'⟩ := (IsIntegralClosure.isIntegral_iff (A := B)).mp hint
  have htt : t'^n = algebraMap A B c := by
    apply (IsFractionRing.injective B L)
    rw [map_pow, ht', hpow, ← IsScalarTower.algebraMap_apply A B L]
  have hgen' : Algebra.adjoin K {algebraMap B L t'} = ⊤ := by
    rw [ht', radicalScaleAdjoin _ hs0, hgen]
  exact oddRadicalRamificationAtPrime P t' c n hgen' hcP hn htt

#print axioms StrongRudin.oddLocalRadicalRamification
end StrongRudin

