import StrongRudin.OddActualKummerGcd

open scoped NumberField IntermediateField
namespace StrongRudin
open NumberField IsDedekindDomain WithZero

private theorem odd_square_index_parity (m : ℤ) :
    (4:ℕ) / Int.gcd 4 (2*m) = if (2:ℤ) ∣ m then 1 else 2 := by
  rw [show (4:ℤ)=2*2 by norm_num,Int.gcd_mul_left]
  have hd : Int.gcd 2 m ∣ (2:ℕ) := Nat.gcd_dvd_left _ _
  rcases (Nat.dvd_prime Nat.prime_two).mp hd with h|h
  · have hn : ¬ (2:ℤ) ∣ m := by
      intro H
      have hd : (2:ℕ) ∣ m.natAbs := (Int.natCast_dvd (m:=2)).mp H
      have eq : Int.gcd 2 m = 2 := Nat.gcd_eq_left hd
      omega
    simp [h,hn]
  · have hp : (2:ℤ) ∣ m := by simpa [h] using Int.gcd_dvd_right (2:ℤ) m
    simp [h,hp]

/-- For the actual quadratic radical in a number-field tower, the
selected relative index is one on even order and two on odd order. -/
theorem oddActualSquareIndex
    {K T : Type*} [Field K] [Field T] [NumberField K] [NumberField T] [Algebra K T]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 T))
    [w.asIdeal.LiesOver v.asIdeal]
    (odd : (4 : 𝓞 K) ∉ v.asIdeal)
    (a : K) (ha : a ≠ 0) (t : T) (ht : t^2 = algebraMap K T a) (genT : K⟮t⟯ = ⊤) :
    w.asIdeal.ramificationIdx (𝓞 K) =
      if (2:ℤ) ∣ -(v.valuation K a).log then 1 else 2 := by
  have h4 : t^4=algebraMap K T (a^2) := by
    rw [map_pow,← ht,← pow_mul]
  rw [oddActualKummerIndex_gcd v w odd (a^2) (pow_ne_zero _ ha) t h4 genT]
  have raw : -(v.valuation K (a^2)).log = 2*(-(v.valuation K a).log) := by
    rw [map_pow,WithZero.log_pow,Int.nsmul_eq_mul]
    push_cast
    ring
  rw [raw,odd_square_index_parity]

#print axioms StrongRudin.oddActualSquareIndex

end StrongRudin
