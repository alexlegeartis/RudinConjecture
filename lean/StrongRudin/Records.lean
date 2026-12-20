import StrongRudin.Positions

/-! Only the classification of complete lists is needed from the first
enumeration. In particular it need not recover the common difference. -/
namespace StrongRudin
open RudinABC

def Survives (N K : ℕ) (q a : ℤ) : Prop :=
  (∀ i < K, idx i ∈ squareIndices N q a) ∨
  (∀ i < K, idx (K-1) - idx i ∈ squareIndices N q a)

private theorem block_five {N : ℕ} {q a : ℤ} (j : ℕ) (f : ℕ → ℕ)
    (hf : ∀ i < 5, f i < 8 ∧ j + f i ∈ squareIndices N q a)
    (hi : ∀ i < 5, ∀ l < 5, f i = f l → i = l) :
    5 ≤ QZ 8 q (a+q*j) := by
  have hsub : (Finset.range 5).image f ⊆ squareIndices 8 q (a+q*j) := by
    intro n hn
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hr,hmem⟩ := hf i (Finset.mem_range.mp hi')
    have hs := ((mem_squareIndices ..).mp hmem).2
    refine (mem_squareIndices ..).mpr ⟨hr,?_⟩
    rw [show q*(f i:ℤ)+(a+q*j)=q*((j+f i:ℕ):ℤ)+a by push_cast; ring]
    exact hs
  have h := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn (fun i h₁ l h₂ => hi i (Finset.mem_range.mp h₁)
    l (Finset.mem_range.mp h₂)),Finset.card_range] at h
  exact h

theorem survives_block {N K : ℕ} {q a : ℤ} (hk : 13 ≤ K) (h : Survives N K q a) :
    ∃ j : ℕ, 5 ≤ QZ 8 q (a+q*j) := by
  have small (i : ℕ) (hi : i < 5) : idx i ≤ 7 :=
    (idx_strict.monotone (show i ≤ 4 by omega)).trans (by decide)
  rcases h with h|h
  · refine ⟨0,block_five (N:=N) 0 idx ?_ (fun _ _ _ _ he => idx_strict.injective he)⟩
    intro i hi
    rw [zero_add]
    exact ⟨by have := small i hi; omega,h i (by omega)⟩
  · let m := idx (K-1)
    have hm : 7 ≤ m := le_trans (by decide : 7 ≤ idx 4)
      (idx_strict.monotone (by omega))
    refine ⟨m-7,block_five (N:=N) (m-7) (fun i => 7-idx i) ?_ ?_⟩
    · intro i hi
      have := small i hi
      rw [show m-7+(7-idx i)=m-idx i by omega]
      exact ⟨by omega,h i (by omega)⟩
    · intro i hi l hl he
      have h₁ := small i hi
      have h₂ := small l hl
      exact idx_strict.injective (by omega)

theorem early_impossible (hs : Through52) (hu : Unique52)
    {N K : ℕ} {q a : ℤ} (h : Short N K q a) (hl : Survives N K q a) : False := by
  obtain ⟨j,hj⟩ := survives_block h.many hl
  have hc : IsCoprime (a+q*j) q := by
    obtain ⟨u,v,hc⟩ := h.primitive
    refine ⟨u,v-u*j,?_⟩
    linear_combination hc
  have sf : Squarefree (Int.gcd (a+q*j) q) := by
    rw [Int.isCoprime_iff_gcd_eq_one.mp hc]
    exact squarefree_one
  have h8 : Record 8 := (record_iff 8).mpr ⟨by decide,4,by decide⟩
  have eq : QZ 8 q (a+q*j) = bench 8 :=
    le_antisymm (hs 8 (by decide) (by decide) q _ h.positive.ne')
      ((bench_le (j:=5) (by decide : 8 ≤ idx 5)).trans hj)
  exact h.ne24 (hu 8 (by decide) h8 q _ h.positive sf eq).1

end StrongRudin
