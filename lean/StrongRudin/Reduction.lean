import StrongRudin.Parity
import StrongRudin.Records
import StrongRudin.Gap

/-! Explicit proof obligations. This module proves the deduction from the
bounds below. In particular, Upper is the end of the spectral argument,
not a formalization of the spectral height theorem itself. -/
namespace StrongRudin
open RudinABC

def HasWindow (N : ℕ) (q a : ℤ) : Prop :=
  ∃ x : ℕ → ℕ,
    (∀ i ≤ 20, x i ∈ squareIndices N q a) ∧
    (∀ i j, i < j → j ≤ 20 → x i < x j) ∧
    (∀ i ≤ 20, x i ≤ x 0 + 90*i)

theorem window_of_short {N K : ℕ} {q a : ℤ} (h : Short N K q a)
    (h22 : 22 ≤ K) (hu : K < 220) : HasWindow N q a := by
  let s := squareIndices N q a
  have hc : s.card = K := h.count
  let e := s.orderEmbOfFin hc
  let x := fun i => if hi : i < K then e ⟨i,hi⟩ else 0
  have hx (i) (hi : i < K) : x i ∈ s := by
    dsimp [x]
    rw [dif_pos hi]
    exact s.orderEmbOfFin_mem hc _
  have bound := span_middle h.excess h22 hu
  have ht (i) (hi : i < K) : x i < 90*(K-20) := by
    have hlt := ((mem_squareIndices ..).mp (hx i hi)).1
    have := h.long
    omega
  obtain ⟨j,hj,hp⟩ := prefix_window h22 x ht
  refine ⟨fun i => x (j+i), fun i hi => hx _ (by omega), ?_, ?_⟩
  · intro i k hik hk
    simp only [x, dif_pos (show j+i < K by omega), dif_pos (show j+k < K by omega)]
    exact e.strictMono (by change j+i < j+k; omega)
  · simpa using hp

/-- The inclusive record search returns one of two lists of indices. -/
def Early : Prop :=
  ∀ N K q a, Short N K q a → 8 ∣ q → K ≤ 21 → N-1 ≤ 156 →
    q ≤ (2:ℤ)^4000 → Survives N K q a

/-- The two consequences of the prime-factor bound used in the proof. -/
def PrimeFloor : Prop :=
  ∀ N K q a, Short N K q a → 8 ∣ q → q ≠ 24 → 22 ≤ K →
    400000000000000000000000 ≤ q ∧ (220 ≤ K → 5*(K:ℝ)+1 ≤ Real.log q)

def ExcludeWindow : Prop :=
  ∀ N K q a, Short N K q a → 8 ∣ q → 22 ≤ K → K < 220 →
    400000000000000000000000 ≤ q → q ≤ (2:ℤ)^4000 → HasWindow N q a → False

/-- The normalized estimate from the sign determinant and the prime integrals.
We use the rounded coefficients proved in section 3 of the supplement. -/
def Determinant : Prop :=
  ∀ N K q a, Short N K q a → 8 ∣ q → 220 ≤ K → K < 1000 →
    let x := (Real.log q - 1) / K
    5 ≤ x → 13.8 - 21/x - (9*Real.sqrt x + 8)/x^2 ≤ x

def Upper : Prop :=
  ∀ N K q a, Short N K q a → 8 ∣ q →
    Real.log q < 2565 + 2*max 0 ((K:ℝ)-220)

theorem log_floor {q : ℤ} (h : (2:ℤ)^4000 < q) : 2565 < Real.log q := by
  have cast_power (n : ℕ) (hn : (2:ℤ)^n < q) : (2:ℝ)^n < (q:ℝ) := by exact_mod_cast hn
  have hr := cast_power 4000 h
  have hlog := Real.log_lt_log (by positivity) hr
  rw [Real.log_pow] at hlog
  have h2 := Real.log_two_gt_d9
  norm_num at hlog
  linarith

/-- Both conjectures share the same seven mathematical inputs. -/
theorem strong_and_super_of_bounds (hs : Through52) (hu : Unique52)
    (early : Early) (primes : PrimeFloor) (windows : ExcludeWindow)
    (det : Determinant) (upper : Upper) : Claim ∧ SuperClaim := by
  apply from_short hs hu
  intro N K q a h
  have h8 := h.eight
  have hU := upper N K q a h h8
  by_cases hk : 220 ≤ K
  · have hk' : (220:ℝ) ≤ K := by exact_mod_cast hk
    have hp := (primes N K q a h h8 h.ne24 (by omega)).2 hk
    obtain ⟨hb,hl,hr⟩ := large_range hk' hp hU
    have hb' : K < 1000 := by exact_mod_cast hb
    exact (determinant_gap hl hr le_rfl le_rfl le_rfl le_rfl).not_ge
      (det N K q a h h8 hk hb' hl)
  have hk' : (K:ℝ) < 220 := by exact_mod_cast (lt_of_not_ge hk)
  rw [max_eq_left (by linarith : (K:ℝ)-220 ≤ 0)] at hU
  have hq : q ≤ (2:ℤ)^4000 := by
    by_contra! hb
    linarith [log_floor hb]
  by_cases he : K ≤ 21
  · exact early_impossible hs hu h (early N K q a h h8 he (span_small h.excess he) hq)
  · have h22 : 22 ≤ K := by omega
    exact windows N K q a h h8 h22 (by omega) (primes N K q a h h8 h.ne24 h22).1 hq
      (window_of_short h h22 (by omega))

end StrongRudin
