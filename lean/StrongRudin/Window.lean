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

/-- The number of missed positions before hit i never exceeds N-K.
Maximize the excess of this number over slope s. -/
theorem prefix_window {N K : ℕ} {q a : ℤ} (h : Short N K q a)
    (last s : ℕ) (limit : N < K + s*(K-last)) :
    HasWindow last (fun i => (s+1)*i) N q a := by
  obtain ⟨x,hx,inc⟩ := enumerate_hits h
  have hk := h.many
  let f := fun i => (x i : ℤ) - ↑((s+1)*i)
  have hz : 0 ∈ Finset.range K := Finset.mem_range.mpr (by omega)
  obtain ⟨j, hj, hm⟩ := Finset.exists_max_image (Finset.range K) f ⟨0,hz⟩
  have hj' := Finset.mem_range.mp hj
  have h0 := hm 0 hz
  simp only [f, Nat.mul_zero, Nat.cast_zero] at h0
  have start : (s+1)*j ≤ x j := by omega
  have gap (i : ℕ) (lo : j ≤ i) (hi : i < K) : x j + i ≤ x i + j := by
    induction i, lo using Nat.le_induction with
    | base => exact le_rfl
    | succ i _ ih =>
      have := inc i (i+1) (by omega) hi
      have := ih (by omega)
      omega
  have lastHit := ((mem_squareIndices ..).mp (hx (K-1) (by omega))).1
  have before := gap (K-1) (by omega) (by omega)
  rw [Nat.add_mul, Nat.one_mul] at start
  have fit : j+last < K := by
    by_contra! short
    have := Nat.mul_le_mul_left s (show K-last ≤ j by omega)
    omega
  refine ⟨fun i => x (j+i), fun i hi => hx _ (by omega), ?_, ?_⟩
  · intro i k hik hkl
    exact inc _ _ (by omega) (by omega)
  · intro i hi
    have hh := hm (j+i) (Finset.mem_range.mpr (by omega))
    simp only [f, Nat.mul_add] at hh
    simp only [Nat.add_zero]
    omega

theorem small_window {N K : ℕ} {q a : ℤ} (h : Short N K q a)
    (hu : K ≤ 21) : HasWindow 8 (fun i => 12*i) N q a := by
  apply prefix_window h 8 11
  have := span_small h.excess h.many hu
  have := h.long
  omega

theorem window_of_short {N K : ℕ} {q a : ℤ} (h : Short N K q a)
    (h22 : 22 ≤ K) (hu : K < 249) : HasWindow 20 (fun i => 101*i) N q a := by
  apply prefix_window h 20 100
  have := span_middle h.excess h22 hu
  have := h.long
  omega

end StrongRudin
