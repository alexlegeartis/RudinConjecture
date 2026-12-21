import StrongRudin.OddActualKummerIndex
import Mathlib.Data.Int.GCD

open scoped NumberField IntermediateField
namespace StrongRudin
open NumberField IsDedekindDomain WithZero

/-- The signed order determines the exact ramification denominator at
the actual chosen odd prime, with no gcd-decomposition supplied. -/
theorem oddActualKummerIndex_gcd
    {K T : Type*} [Field K] [Field T] [NumberField K] [NumberField T] [Algebra K T]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 T))
    [w.asIdeal.LiesOver v.asIdeal]
    (odd : (4 : 𝓞 K) ∉ v.asIdeal)
    (a : K) (ha : a ≠ 0) (t : T) (ht : t^4 = algebraMap K T a)
    (genT : K⟮t⟯ = ⊤) :
    w.asIdeal.ramificationIdx (𝓞 K) = 4 / (Int.gcd 4 (-(v.valuation K a).log)) := by
  let m := -(v.valuation K a).log
  let d := Int.gcd 4 m
  have hD : 0<d := Int.gcd_pos_of_ne_zero_left m (by norm_num)
  obtain ⟨k,j,hg,h4,hm⟩ := Int.exists_gcd_one hD
  have hp : (0:ℤ) < (d:ℤ) := by exact_mod_cast hD
  have kpos : (0:ℤ)<k := by
    by_contra! h
    have bad := mul_nonpos_of_nonpos_of_nonneg h hp.le
    linarith only [bad,h4]
  let kN := k.toNat
  have kI : (kN:ℤ)=k := Int.toNat_of_nonneg kpos.le
  have hkN : 0<kN := by exact_mod_cast (show (0:ℤ)<(kN:ℤ) by rwa [kI])
  have fours : (4:ℕ)=kN*d := by
    rw [← kI] at h4
    exact_mod_cast h4
  have divEq : (4:ℕ)/d=kN := by
    rw [fours,Nat.mul_div_cancel _ hD]
  change w.asIdeal.ramificationIdx (𝓞 K) = 4/d
  rw [divEq]
  apply oddActualKummerIndex v w odd a ha t ht genT kN hkN (d:ℤ) j hp.ne'
  · rw [kI,mul_comm]; exact h4
  · rw [kI]; exact hg
  · rw [mul_comm]; exact hm

#print axioms StrongRudin.oddActualKummerIndex_gcd
end StrongRudin
