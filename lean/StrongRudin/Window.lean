import StrongRudin.Positions

/-! The two window bounds used by the same quartet test. -/
namespace StrongRudin
open RudinABC

def HasWindow (last : ℕ) (bound : ℕ → ℕ) (N : ℕ) (q a : ℤ) : Prop :=
  ∃ x : ℕ → ℕ,
    (∀ i ≤ last, x i ∈ squareIndices N q a) ∧
    (∀ i j, i < j → j ≤ last → x i < x j) ∧
    (∀ i ≤ last, x i ≤ x 0 + bound i)

private theorem enumerate_hits {N K : ℕ} {q a : ℤ} (h : Short N K q a) :
    ∃ x : ℕ → ℕ, (∀ i < K, x i ∈ squareIndices N q a) ∧
      (∀ i j, i < j → j < K → x i < x j) := by
  let s := squareIndices N q a
  have hc : s.card = K := h.count
  let e := s.orderEmbOfFin hc
  refine ⟨fun i => if hi : i < K then e ⟨i,hi⟩ else 0,?_,?_⟩
  · intro i hi
    simp only [dif_pos hi]
    exact s.orderEmbOfFin_mem hc _
  · intro i j ij hj
    simp only [dif_pos (ij.trans hj),dif_pos hj]
    exact e.strictMono ij

theorem small_window {N K : ℕ} {q a : ℤ} (h : Short N K q a)
    (hu : K ≤ 21) : HasWindow 12 (fun _ => 155) N q a := by
  obtain ⟨x,hx,inc⟩ := enumerate_hits h
  have hl := h.many
  refine ⟨x,fun i hi => hx i (by omega),fun i j ij hj => inc i j ij (by omega),?_⟩
  intro i hi
  have := ((mem_squareIndices ..).mp (hx i (by omega))).1
  have := span_small h.excess hu
  change x i ≤ x 0 + 155
  omega

theorem window_of_short {N K : ℕ} {q a : ℤ} (h : Short N K q a)
    (h22 : 22 ≤ K) (hu : K < 249) : HasWindow 20 (fun i => 101*i) N q a := by
  obtain ⟨x,hx,inc⟩ := enumerate_hits h
  have bound := span_middle h.excess h22 hu
  have ht (i) (hi : i < K) : x i < 101*(K-20) := by
    have := ((mem_squareIndices ..).mp (hx i hi)).1
    have := h.long
    omega
  obtain ⟨j,hj,hp⟩ := prefix_window h22 x ht
  refine ⟨fun i => x (j+i), fun i hi => hx _ (by omega), ?_, ?_⟩
  · intro i k hik hk
    exact inc _ _ (by omega) (by omega)
  · simpa using hp

end StrongRudin
