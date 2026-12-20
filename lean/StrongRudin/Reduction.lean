import StrongRudin.Minimum
import Mathlib.Analysis.Complex.ExponentialBounds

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

/-- This local input is the consequence of the inclusive early enumeration:
either survivor has a block attaining the benchmark count at length eight. -/
def Early : Prop :=
  ∀ N K q a, Short N K q a → K ≤ 21 → N-1 ≤ 156 → q ≤ (2:ℤ)^4000 →
    ∃ j : ℕ, j + 8 ≤ N ∧ QZ 8 q (a+q*j) = bench 8

def PrimeFloor : Prop :=
  ∀ N K q a, Short N K q a → 22 ≤ K → 400000000000000000000000 ≤ q

def ExcludeWindow : Prop :=
  ∀ N K q a, Short N K q a → 22 ≤ K → K < 220 →
    400000000000000000000000 ≤ q → q ≤ (2:ℤ)^4000 → HasWindow N q a → False

def Determinant : Prop :=
  ∀ N K q a, Short N K q a → 220 ≤ K →
    2590 + 5*((K:ℝ)-220) < Real.log q

def Upper : Prop :=
  ∀ N K q a, Short N K q a →
    Real.log q < 2565 + 410*Real.log (max 1 ((K:ℝ)/220))

theorem early_impossible (hu : Unique52) {N K : ℕ} {q a : ℤ}
    (h : Short N K q a) (j : ℕ) (hb : QZ 8 q (a+q*j) = bench 8) : False := by
  have hc : IsCoprime (a+q*j) q := by
    obtain ⟨u,v,hc⟩ := h.primitive
    refine ⟨u,v-u*j,?_⟩
    linear_combination hc
  have hs : Squarefree (Int.gcd (a+q*j) q) := by
    rw [Int.isCoprime_iff_gcd_eq_one.mp hc]
    exact squarefree_one
  have hr : Record 8 := by
    refine ⟨by decide,?_⟩
    have u : bench 7 < bench 8 := by
      have sub : squareIndices 7 24 1 ⊂ squareIndices 8 24 1 := by
        constructor
        · intro i hi
          rw [mem_squareIndices] at hi ⊢
          exact ⟨by omega,hi.2⟩
        · intro hsub
          have h7 : 7 ∈ squareIndices 8 24 1 :=
            (mem_squareIndices ..).mpr ⟨by decide,13,by norm_num⟩
          have := ((mem_squareIndices ..).mp (hsub h7)).1
          omega
      exact Finset.card_lt_card sub
    exact u
  obtain ⟨hq,ha⟩ := hu 8 (by decide) hr q _ h.positive hs hb
  obtain ⟨x,hx⟩ := h.start
  have ha0 : 0 ≤ a := by rw [hx]; exact mul_self_nonneg x
  exact h.different ⟨hq,by rw [hq] at ha; omega⟩

theorem log_floor {q : ℤ} (h : (2:ℤ)^4000 < q) : 2590 < Real.log q := by
  have cast_power (n : ℕ) (hn : (2:ℤ)^n < q) : (2:ℝ)^n < (q:ℝ) := by exact_mod_cast hn
  have hr := cast_power 4000 h
  have hlog := Real.log_lt_log (by positivity) hr
  rw [Real.log_pow] at hlog
  have h2 := Real.log_two_gt_d9
  norm_num at hlog
  linarith

theorem compare_large (k : ℝ) (hk : 220 ≤ k) :
    2565 + 410*Real.log (max 1 (k/220)) < 2590 + 5*(k-220) := by
  rw [max_eq_right (by linarith : 1 ≤ k/220)]
  have ht := Real.log_le_sub_one_of_pos (show 0 < k/220 by linarith)
  linarith

/-- Five open inputs, plus the two statements of González-Jiménez and Xarles. -/
theorem strong_and_super_of_bounds (hs : Through52) (hu : Unique52)
    (early : Early) (primes : PrimeFloor) (windows : ExcludeWindow)
    (det : Determinant) (upper : Upper) : Claim ∧ SuperClaim := by
  apply from_short hs hu
  intro N K q a h
  have hU := upper N K q a h
  by_cases hk : 220 ≤ K
  · have hk' : (220:ℝ) ≤ K := by exact_mod_cast hk
    exact (det N K q a h hk).not_ge (hU.trans (compare_large K hk')).le
  have hk' : (K:ℝ) < 220 := by exact_mod_cast (lt_of_not_ge hk)
  rw [max_eq_left (by linarith : (K:ℝ)/220 ≤ 1),Real.log_one] at hU
  have hq : q ≤ (2:ℤ)^4000 := by
    by_contra! hb
    linarith [log_floor hb]
  by_cases he : K ≤ 21
  · obtain ⟨j,_,hb⟩ := early N K q a h he (span_small h.excess he) hq
    exact early_impossible hu h j hb
  · have h22 : 22 ≤ K := by omega
    exact windows N K q a h h22 (by omega) (primes N K q a h h22) hq
      (window_of_short h h22 (by omega))

end StrongRudin
