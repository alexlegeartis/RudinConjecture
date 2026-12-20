import StrongRudin.Positions

/-! A common 21-hit window for the entire middle range. -/
namespace StrongRudin
open RudinABC

def HasWindow (N : ℕ) (q a : ℤ) : Prop :=
  ∃ x : ℕ → ℕ,
    (∀ i ≤ 20, x i ∈ squareIndices N q a) ∧
    (∀ i j, i < j → j ≤ 20 → x i < x j) ∧
    (∀ i ≤ 20, x i ≤ x 0 + 101*i)

theorem window_of_short {N K : ℕ} {q a : ℤ} (h : Short N K q a)
    (h22 : 22 ≤ K) (hu : K < 249) : HasWindow N q a := by
  let s := squareIndices N q a
  have hc : s.card = K := h.count
  let e := s.orderEmbOfFin hc
  let x := fun i => if hi : i < K then e ⟨i,hi⟩ else 0
  have hx (i) (hi : i < K) : x i ∈ s := by
    dsimp [x]
    rw [dif_pos hi]
    exact s.orderEmbOfFin_mem hc _
  have bound := span_middle h.excess h22 hu
  have ht (i) (hi : i < K) : x i < 101*(K-20) := by
    have hlt := ((mem_squareIndices ..).mp (hx i hi)).1
    have := h.long
    omega
  obtain ⟨j,hj,hp⟩ := prefix_window h22 x ht
  refine ⟨fun i => x (j+i), fun i hi => hx _ (by omega), ?_, ?_⟩
  · intro i k hik hk
    simp only [x, dif_pos (show j+i < K by omega), dif_pos (show j+k < K by omega)]
    exact e.strictMono (by change j+i < j+k; omega)
  · simpa using hp

end StrongRudin
