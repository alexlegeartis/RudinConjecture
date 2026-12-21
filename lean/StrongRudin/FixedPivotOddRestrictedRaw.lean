import StrongRudin.FixedPivotOddRestrictedArithmetic
import StrongRudin.FixedPivotFinitePrime
import Mathlib.Data.Nat.Factorization.Basic

namespace StrongRudin.FixedPivot.ActualCompletion
open StrongRudin.Numeric.Concrete IsDedekindDomain NumberField WithZero
open scoped NumberField StrongRudin.FixedPivot.ActualCompletion

theorem restrictedPlace_raw_rational
    {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
    (v : NumberField.FinitePlace F) {x : ℚ} (hx : x ≠ 0) :
    -((restrictedPlace (K:=K) v).maximalIdeal.valuation K (x : K)).log =
      (NumberFieldWeights.e (restrictedPlace (K:=K) v):ℤ) * padicValRat (prime v) x := by
  let u := restrictedPlace (K:=K) v
  let p := prime u
  have : Fact p.Prime := ⟨GlobalFinitePlaces.rationalPrime_prime u⟩
  have hspan : Ideal.span {(p:ℤ)} = GlobalFinitePlaces.contractedIdeal u :=
    (Int.span_natAbs (Submodule.IsPrincipal.generator (GlobalFinitePlaces.contractedIdeal u))).trans
      (Ideal.span_singleton_generator (GlobalFinitePlaces.contractedIdeal u))
  have hl : u.maximalIdeal.asIdeal.LiesOver (rationalPrime p).asIdeal := ⟨hspan⟩
  have he : (rationalPrime p).asIdeal.ramificationIdx' u.maximalIdeal.asIdeal =
      NumberFieldWeights.e u :=
    Ideal.ramificationIdx'_eq_ramificationIdx _ _ (rationalPrime p).ne_bot
  have hp : p = prime v := restrictedPlace_prime (K:=K) v
  change rawExponent (u.maximalIdeal.valuation K) (algebraMap ℚ K x) = _
  rw [finitePrime_rawExponent_rat (p := p) u.maximalIdeal hx, he, hp]

theorem restrictedPlace_raw_nat_factorization
    {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
    (v : NumberField.FinitePlace F) (D : ℕ) (hD : D ≠ 0) :
    -((restrictedPlace (K:=K) v).maximalIdeal.valuation K (D : K)).log =
      (NumberFieldWeights.e (restrictedPlace (K:=K) v):ℤ) * (D.factorization (prime v) : ℤ) := by
  have h := restrictedPlace_raw_rational (K:=K) v (x := (D:ℚ)) (by exact_mod_cast hD)
  simpa only [Rat.cast_natCast, padicValRat.of_nat,
    Nat.factorization_def _ (GlobalFinitePlaces.rationalPrime_prime v)] using h

theorem restrictedPlace_raw_nat_even
    {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
    (v : NumberField.FinitePlace F) (D : ℕ) (hD : D ≠ 0) :
    Even (-((restrictedPlace (K:=K) v).maximalIdeal.valuation K (D : K)).log) ↔
      Even (NumberFieldWeights.e (restrictedPlace (K:=K) v):ℤ) ∨
      Even (D.factorization (prime v) : ℤ) := by
  rw [restrictedPlace_raw_nat_factorization v D hD, Int.even_mul]

#print axioms restrictedPlace_raw_nat_even
#print axioms restrictedPlace_raw_rational
#print axioms restrictedPlace_raw_nat_factorization
end StrongRudin.FixedPivot.ActualCompletion
