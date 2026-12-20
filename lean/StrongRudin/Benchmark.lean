import RudinABC.Normalize
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.NormNum

/-! Integer progressions, with the same signed count as in the ordinary theorem.
The explicit roots suffice for a lower bound on the benchmark. -/
namespace StrongRudin
open RudinABC

noncomputable def bench (N : ℕ) : ℕ := QZ N 24 1
def Claim : Prop := ∀ N : ℕ, 6 ≤ N → ∀ q a : ℤ, q ≠ 0 → QZ N q a ≤ bench N
def Through52 : Prop :=
  ∀ N : ℕ, 6 ≤ N → N ≤ 52 → ∀ q a : ℤ, q ≠ 0 → QZ N q a ≤ bench N

def root (j : ℕ) := 3 * j + (if j % 2 = 0 then 1 else 2)
def idx (j : ℕ) := (root j)^2 / 24

theorem root_identity (j : ℕ) : 24 * idx j + 1 = (root j)^2 := by
  obtain ⟨m, hm⟩ : ∃ m : ℕ, (root j)^2 = 24 * m + 1 := by
    let k := j / 4
    have hj : j = 4*k ∨ j = 4*k+1 ∨ j = 4*k+2 ∨ j = 4*k+3 := by dsimp [k]; omega
    unfold root
    rcases hj with h | h | h | h
    · rw [if_pos (by omega), h]
      exact ⟨6*k^2+k, by ring⟩
    · rw [if_neg (by omega), h]
      exact ⟨6*k^2+5*k+1, by ring⟩
    · rw [if_pos (by omega), h]
      exact ⟨6*k^2+7*k+2, by ring⟩
    · rw [if_neg (by omega), h]
      exact ⟨6*k^2+11*k+5, by ring⟩
  unfold idx
  omega

theorem idx_strict : StrictMono idx := by
  intro i j h
  have h' : root i < root j := by unfold root; split <;> split <;> omega
  have h'' := Nat.pow_lt_pow_left h' (by decide : 2 ≠ 0)
  have a := root_identity i
  have b := root_identity j
  omega

theorem bench_lower {j N : ℕ} (h : idx j < N) : j + 1 ≤ bench N := by
  classical
  have sub : (Finset.range (j+1)).image idx ⊆ squareIndices N 24 1 := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hx
    have hij := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    refine (mem_squareIndices ..).mpr ⟨lt_of_le_of_lt (idx_strict.monotone hij) h, ?_⟩
    refine ⟨(root i : ℤ), ?_⟩
    exact_mod_cast (root_identity i).trans (pow_two _)
  have hr := Finset.card_le_card sub
  rw [Finset.card_image_of_injective _ idx_strict.injective, Finset.card_range] at hr
  exact hr

theorem bench_mono : Monotone bench := by
  intro n m h
  unfold bench QZ
  apply Finset.card_le_card
  intro i hi
  rw [mem_squareIndices] at hi ⊢
  exact ⟨lt_of_lt_of_le hi.1 h, hi.2⟩

theorem span_bound {N K : ℕ} (h : bench N < K) : N ≤ idx (K-1) := by
  by_contra! bad
  have := bench_lower bad
  omega

theorem span_quadratic {N K : ℕ} (h : bench N < K) :
    2*K + 8*N ≤ 3*K*K := by
  have le := span_bound h
  have hk : 0 < K := Nat.zero_lt_of_lt h
  have p : root (K-1)+1 ≤ 3*K := by unfold root; split <;> omega
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show 3*K ≠ 0 by omega)
  have sq := Nat.pow_le_pow_left (show root (K-1) ≤ m by omega) 2
  have eq : (3*K)^2+1 = m^2+2*(3*K) := by rw [hm,Nat.succ_eq_add_one]; ring
  nlinarith [root_identity (K-1)]

theorem span_small {N K : ℕ} (he : bench N < K) (lo : 13 ≤ K) (hi : K ≤ 21) :
    N+1 < K + 11*(K-8) := by
  have pos : 0 ≤ ((K:ℤ)-13) * (21-K) := mul_nonneg (by omega) (by omega)
  have h : (2:ℤ)*K + 8*N ≤ 3*K*K := by exact_mod_cast span_quadratic he
  have h' : (N:ℤ)+1 < K + 11*((K:ℤ)-8) := by nlinarith
  omega

theorem span_middle {N K : ℕ} (he : bench N < K) (lo : 22 ≤ K) (hi : K < 249) :
    N+1 < K + 100*(K-20) := by
  have pos : 0 ≤ ((K:ℤ)-22) * (248-K) := mul_nonneg (by omega) (by omega)
  have h : (2:ℤ)*K + 8*N ≤ 3*K*K := by exact_mod_cast span_quadratic he
  have h' : (N:ℤ)+1 < K + 100*((K:ℤ)-20) := by nlinarith
  omega

end StrongRudin
