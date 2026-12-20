import StrongRudin.Parity
import StrongRudin.Records
import StrongRudin.Window
import StrongRudin.Determinant

/-! Remaining mathematical inputs to the joint reduction. -/
namespace StrongRudin
open RudinABC

/-- The inclusive record search returns one of two lists of indices. -/
def Early : Prop :=
  ∀ N K q a, Short N K q a → 8 ∣ q → K ≤ 21 → N-1 ≤ 156 →
    q ≤ (2:ℤ)^4000 → Survives N K q a

/-- Seventeen distinct odd prime divisors, with the power of two separated. -/
def PrimeFloor : Prop :=
  ∀ N K q a, Short N K q a → 8 ∣ q → q ≠ 24 → 22 ≤ K → K < 249 →
    ∃ S : Finset ℕ, OddPrimes S ∧ S.card = 17 ∧ (8:ℤ)*(↑(∏ p ∈ S, p) : ℤ) ∣ q

def ExcludeWindow : Prop :=
  ∀ N K q a, Short N K q a → 8 ∣ q → 22 ≤ K → K < 249 →
    400000000000000000000000 ≤ q → q ≤ (2:ℤ)^4000 → HasWindow N q a → False

/-- Construct a nonzero minor with the two bounds of Section 5.
The numerical contradiction is proved in StrongRudin.Determinant. -/
def Determinant : Prop :=
  ∀ N K q a, Short N K q a → 8 ∣ q → 249 ≤ K →
    ∃ (S : Finset ℕ) (D : ℤ), OddPrimes S ∧ S.card = K-11 ∧ D ≠ 0 ∧
      divisibilityBound K S ≤ Real.log |(D:ℝ)| ∧
      Real.log |(D:ℝ)| ≤ hadamardBound K (Real.log q)

/-- The spectral estimate after averaging over windows, before the linear bound. -/
def Upper : Prop :=
  ∀ N K q a, Short N K q a → 8 ∣ q →
    0.021 * Real.log q / 2 ≤ windowRate K

/-- Both conjectures share the same seven mathematical inputs. -/
theorem strong_and_super_of_bounds (hs : Through52) (hu : Unique52)
    (early : Early) (primes : PrimeFloor) (windows : ExcludeWindow)
    (det : Determinant) (upper : Upper) : Claim ∧ SuperClaim := by
  apply from_short hs hu
  intro N K q a h
  have h8 := h.eight
  have hU := spectral_envelope (K := (K:ℝ)) (by exact_mod_cast h.many) (upper N K q a h h8)
  by_cases hk : 249 ≤ K
  · have hk' : (249:ℝ) ≤ K := by exact_mod_cast hk
    rw [max_eq_left hk'] at hU
    obtain ⟨S, D, hp, hc, _, hl, hr⟩ := det N K q a h h8 hk
    exact (determinant_gap hk hU hp hc).not_ge (hl.trans hr)
  have hk' : (K:ℝ) ≤ 249 := by exact_mod_cast (show K ≤ 249 by omega)
  rw [max_eq_right hk'] at hU
  have hq := step_cap hU
  by_cases he : K ≤ 21
  · exact early_impossible hs hu h (early N K q a h h8 he (span_small h.excess he) hq)
  · have h22 : 22 ≤ K := by omega
    obtain ⟨S, hp, hc, hd⟩ := primes N K q a h h8 h.ne24 h22 (by omega)
    exact windows N K q a h h8 h22 (by omega) (prime_floor h.positive hp hc hd) hq
      (window_of_short h h22 (by omega))

end StrongRudin
