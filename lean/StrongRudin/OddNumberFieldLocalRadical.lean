import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

attribute [local instance] FractionRing.liftAlgebra FractionRing.isScalarTower_liftAlgebra

open Polynomial NumberField
open scoped NumberField
set_option synthInstance.maxHeartbeats 1800
set_option maxHeartbeats 60000
namespace StrongRudin

/-- At the selected prime, adjoining a unit radical of invertible exponent is unramified. -/
theorem oddNumFieldRadicalAtPrime
    {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (P : Ideal (𝓞 L)) [P.IsPrime] (t : 𝓞 L) (a : 𝓞 K) (n : ℕ)
    (hgen : Algebra.adjoin K {algebraMap (𝓞 L) L t} = ⊤)
    (ha : algebraMap (𝓞 K) (𝓞 L) a ∉ P) (hn : (n : 𝓞 L) ∉ P)
    (ht : t^n = algebraMap (𝓞 K) (𝓞 L) a) :
    P.ramificationIdx (𝓞 K) = 1 := by
  have : Module.Finite (𝓞 K) (𝓞 L) := Module.Finite.of_restrictScalars_finite ℤ _ _
  have htint : IsIntegral (𝓞 K) t := IsIntegralClosure.isIntegral (𝓞 K) L t
  let f : (𝓞 K)[X] := X^n - C a
  have hf : aeval t f = 0 := by simp [f, ht]
  obtain ⟨g, hg⟩ := minpoly.isIntegrallyClosed_dvd htint hf
  have hprod : aeval t (derivative (minpoly (𝓞 K) t)) * aeval t g = (n : 𝓞 L) * t^(n-1) := by
    have h := congrArg (fun k : (𝓞 K)[X] => aeval t (derivative k)) hg
    have hh : aeval t (minpoly (𝓞 K) t) = 0 := minpoly.aeval (𝓞 K) t
    simpa [f, derivative_mul, derivative_X_pow, hh, mul_comm] using h.symm
  have htP : t ∉ P := by
    intro h
    have h₁ : Ideal.Quotient.mk P (algebraMap (𝓞 K) (𝓞 L) a) ≠ 0 :=
      fun h => ha (Ideal.Quotient.eq_zero_iff_mem.mp h)
    have hn₀ : n ≠ 0 := by
      intro h
      subst n
      exact hn (by simp)
    have hz : Ideal.Quotient.mk P t = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
    apply h₁
    rw [← ht, map_pow, hz, zero_pow hn₀]
  have hd : aeval t (derivative (minpoly (𝓞 K) t)) ∉ P := by
    intro h
    have hm := P.mul_mem_right (aeval t g) h
    rw [hprod] at hm
    have hin := ‹P.IsPrime›.mem_or_mem hm
    rcases hin with hcast | hp
    · exact hn hcast
    · exact htP (‹P.IsPrime›.mem_of_pow_mem _ hp)
  have hunr : Algebra.IsUnramifiedAt (𝓞 K) P := by
    by_contra hbad
    have hp := (dvd_differentIdeal_iff (A := 𝓞 K) (B := 𝓞 L) (P := P)).mpr hbad
    rw [Ideal.dvd_iff_le] at hp
    exact hd (hp (aeval_derivative_mem_differentIdeal (𝓞 K) K L t hgen))
  exact Ideal.ramificationIdx_eq_one P (𝓞 K)


/-- Scaling a radical by a nonzero base element leaves the field generator unchanged. -/
theorem oddNumberFieldScaleAdjoin {K L : Type*} [Field K] [Field L] [Algebra K L]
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

theorem oddNumberFieldLocalRadical
    {K L : Type*} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L]
    (v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)) (P : Ideal (𝓞 L)) [P.IsPrime]
    (hP : P.comap (algebraMap (𝓞 K) (𝓞 L)) = v.asIdeal)
    (a : K) (t : L) (n : ℕ)
    (hgen : Algebra.adjoin K {t} = ⊤)
    (ha : v.valuation K a = 1)
    (hn : (n : 𝓞 L) ∉ P)
    (ht : t^n = algebraMap K L a) :
    P.ramificationIdx (𝓞 K) = 1 := by
  obtain ⟨b,s,hs⟩ := v.exists_primeCompl_mul_eq_of_integer a ha.le
  have hs1 : v.valuation K (algebraMap (𝓞 K) K (s : 𝓞 K)) = 1 :=
    v.valuation_eq_one_iff_notMem.mpr s.property
  have hb1 : v.valuation K (algebraMap (𝓞 K) K b) = 1 := by
    rw [← hs, map_mul, ha, hs1, mul_one]
  have hs0 : algebraMap (𝓞 K) K (s : 𝓞 K) ≠ 0 := by
    intro h
    rw [h, map_zero] at hs1
    exact zero_ne_one hs1
  have hn0 : n ≠ 0 := by
    intro h
    subst n
    exact hn (by simp)
  let c : 𝓞 K := (s : 𝓞 K)^(n-1) * b
  have hc1 : v.valuation K (algebraMap (𝓞 K) K c) = 1 := by
    simp only [c, map_mul, map_pow, hs1, hb1, one_pow, mul_one]
  have hcP : algebraMap (𝓞 K) (𝓞 L) c ∉ P := by
    change c ∉ P.comap (algebraMap (𝓞 K) (𝓞 L))
    rw [hP]
    exact v.valuation_eq_one_iff_notMem.mp hc1
  have hpow : (algebraMap K L (algebraMap (𝓞 K) K (s : 𝓞 K)) * t)^n = algebraMap (𝓞 K) L c := by
    have he : (algebraMap (𝓞 K) K (s : 𝓞 K))^n * a = algebraMap (𝓞 K) K c := by
      rw [show n = n-1+1 by omega, pow_succ, mul_assoc, mul_comm (algebraMap (𝓞 K) K (s : 𝓞 K)) a, hs]
      simp only [c, map_mul, map_pow]
    rw [mul_pow, ht, ← map_pow, ← map_mul, he, IsScalarTower.algebraMap_apply (𝓞 K) K L]
  have hint : IsIntegral (𝓞 K) (algebraMap K L (algebraMap (𝓞 K) K (s : 𝓞 K)) * t) := by
    exact IsIntegral.of_pow (Nat.pos_of_ne_zero hn0) (hpow.symm ▸ isIntegral_algebraMap)
  obtain ⟨t',ht'⟩ := (IsIntegralClosure.isIntegral_iff (A := 𝓞 L)).mp hint
  have htt : t'^n = algebraMap (𝓞 K) (𝓞 L) c := by
    apply (IsFractionRing.injective (𝓞 L) L)
    rw [map_pow, ht', hpow, ← IsScalarTower.algebraMap_apply (𝓞 K) (𝓞 L) L]
  have hgen' : Algebra.adjoin K {algebraMap (𝓞 L) L t'} = ⊤ := by
    rw [ht', oddNumberFieldScaleAdjoin _ hs0, hgen]
  exact oddNumFieldRadicalAtPrime P t' c n hgen' hcP hn htt

#print axioms StrongRudin.oddNumberFieldLocalRadical
end StrongRudin
