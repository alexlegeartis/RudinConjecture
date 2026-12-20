import StrongRudin.Minimum

/-! Exact positions, record lengths, and the step 24 case of the minimum
argument. All indices in this file are zero-based. -/
namespace StrongRudin
open RudinABC

theorem index_iff (n : ℕ) :
    IsSquare (24*(n:ℤ)+1) ↔ ∃ j, n = idx j := by
  constructor
  · intro hs
    have hs' : IsSquare ((24*n+1:ℕ):ℤ) := by push_cast; exact hs
    obtain ⟨x,hx⟩ := (isSquare_intNatCast_iff _).mp hs'
    have hmod : (x % 6 * (x % 6)) % 6 = 1 := by
      rw [← Nat.mul_mod, ← hx]
      omega
    have test : ∀ i : Fin 6, (i.val*i.val)%6 = 1 → i.val = 1 ∨ i.val = 5 := by decide
    have hr : x % 6 = 1 ∨ x % 6 = 5 := test ⟨x%6, by omega⟩ hmod
    obtain ⟨j,hj⟩ : ∃ j, root j = x := by
      rcases hr with h|h
      · exact ⟨2*(x/6), by unfold root; split <;> omega⟩
      · exact ⟨2*(x/6)+1, by unfold root; split <;> omega⟩
    have hi := root_identity j
    rw [hj,pow_two] at hi
    exact ⟨j,by omega⟩
  · rintro ⟨j,rfl⟩
    refine ⟨(root j : ℤ), ?_⟩
    exact_mod_cast (root_identity j).trans (pow_two _)

theorem bench_le {j N : ℕ} (h : N ≤ idx j) : bench N ≤ j := by
  have sub : squareIndices N 24 1 ⊆ (Finset.range j).image idx := by
    intro n hn
    obtain ⟨hn,hs⟩ := (mem_squareIndices ..).mp hn
    obtain ⟨i,rfl⟩ := (index_iff _).mp hs
    exact Finset.mem_image.mpr ⟨i,Finset.mem_range.mpr
      (idx_strict.lt_iff_lt.mp (hn.trans_le h)), rfl⟩
  exact (Finset.card_le_card sub).trans
    (Finset.card_image_le.trans (Finset.card_range j).le)

theorem record_iff (N : ℕ) : Record N ↔ 8 ≤ N ∧ ∃ j, N = idx j + 1 := by
  constructor
  · rintro ⟨hn,h⟩
    refine ⟨hn,bench (N-1),?_⟩
    have h₀ : N-1 ≤ idx (bench (N-1)) := by
      by_contra! he
      have := bench_lower he
      omega
    have h₁ : idx (bench (N-1)) < N := by
      by_contra! he
      exact h.not_ge (bench_le he)
    omega
  · rintro ⟨hn,j,rfl⟩
    exact ⟨hn,lt_of_le_of_lt (bench_le (j:=j) (by omega))
      (bench_lower (j:=j) (by omega))⟩

/-- Any noninitial block of at least thirteen hits spans strictly more
positions than the initial block. -/
theorem shifted_gap {s m : ℕ} (hs : 1 ≤ s) (hm : 12 ≤ m) :
    idx s + idx m < idx (s+m) := by
  have e₁ : root s ≤ 3*s+2 := by unfold root; split <;> omega
  have e₂ : root m ≤ 3*m+2 := by unfold root; split <;> omega
  have e₃ : 3*(s+m)+1 ≤ root (s+m) := by unfold root; split <;> omega
  have h₁ := Nat.pow_le_pow_left e₁ 2
  have h₂ := Nat.pow_le_pow_left e₂ 2
  have h₃ := Nat.pow_le_pow_left e₃ 2
  have hsm : 12*s + m ≤ s*m + 12 := by
    have h : 0 ≤ ((s:ℤ)-1)*((m:ℤ)-12) := mul_nonneg (by omega) (by omega)
    have he : (12:ℤ)*s+m ≤ (s:ℤ)*m+12 := by linarith
    exact_mod_cast he
  nlinarith [root_identity s, root_identity m, root_identity (s+m)]

theorem first_index {a : ℤ} (ha : IsSquare a) (hc : IsCoprime a 24) :
    ∃ s, a = 24*(idx s:ℤ)+1 := by
  obtain ⟨r,hr⟩ := ha
  obtain ⟨u,v,hv⟩ := hc
  have hr₂ : r % 2 ≠ 0 := by
    intro he
    obtain ⟨z,hz⟩ := Int.dvd_of_emod_eq_zero he
    have hx : (2:ℤ) ∣ 1 := ⟨u*2*z^2+12*v, by rw [← hv,hr,hz]; ring⟩
    norm_num at hx
  have hr₃ : r % 3 ≠ 0 := by
    intro he
    obtain ⟨z,hz⟩ := Int.dvd_of_emod_eq_zero he
    have hx : (3:ℤ) ∣ 1 := ⟨u*3*z^2+8*v, by rw [← hv,hr,hz]; ring⟩
    norm_num at hx
  have all : ∀ i : Fin 24, (i.val:ℤ) % 2 ≠ 0 → (i.val:ℤ) % 3 ≠ 0 →
      ((i.val:ℤ)*i.val) % 24 = 1 := by decide
  have ha1 : a % 24 = 1 := by
    rw [hr,Int.mul_emod]
    let i : Fin 24 := ⟨(r%24).toNat,by omega⟩
    have hi : (i.val:ℤ) = r%24 := by dsimp [i]; omega
    rw [← hi]
    exact all i (by omega) (by omega)
  have h0 : 0 ≤ a := hr.symm ▸ mul_self_nonneg r
  let n := (a/24).toNat
  have hn : a = 24*(n:ℤ)+1 := by dsimp [n]; omega
  obtain ⟨s,hs⟩ := (index_iff n).mp (by rw [← hn]; exact ⟨r,hr⟩)
  exact ⟨s,by rw [← hs]; exact hn⟩

theorem Short.ne24 {N K : ℕ} {q a : ℤ} (h : Short N K q a) : q ≠ 24 := by
  rintro rfl
  obtain ⟨s,hs⟩ := first_index h.start h.primitive
  have hs' : 1 ≤ s := by
    by_contra! hz
    have he : s = 0 := by omega
    exact h.different ⟨rfl,by rw [hs,he]; decide⟩
  have hg := shifted_gap hs' (show 12 ≤ K-1 by have := h.many; omega)
  have hspan := span_bound h.excess
  let S := (Finset.range (K-1)).image (fun j => idx (s+j))
  have sub : (squareIndices N 24 a).image (fun i => idx s + i) ⊆ S := by
    intro n hn
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hn
    obtain ⟨hi,his⟩ := (mem_squareIndices ..).mp hi
    obtain ⟨j,hj⟩ := (index_iff (idx s+i)).mp (by
      rw [show 24*((idx s+i:ℕ):ℤ)+1 = 24*(i:ℤ)+a by push_cast; rw [hs]; ring]
      exact his)
    have lo : s ≤ j := idx_strict.le_iff_le.mp (by omega)
    have up : j < s+(K-1) := idx_strict.lt_iff_lt.mp (by omega)
    exact Finset.mem_image.mpr ⟨j-s,Finset.mem_range.mpr (by omega),
      by rw [Nat.add_sub_of_le lo,← hj]⟩
  have hh := (Finset.card_le_card sub).trans
    (Finset.card_image_le.trans (Finset.card_range (K-1)).le)
  rw [Finset.card_image_of_injective _ (fun _ _ he => Nat.add_left_cancel he)] at hh
  have hc : (squareIndices N 24 a).card = K := h.count
  have := h.many
  omega

end StrongRudin
