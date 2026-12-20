import StrongRudin.Reduction

/-! Eight threshold statements encode the two small-length inputs.
All progressions, including the shorter ones obtained by normalization,
can be extended to a record. The arithmetic classification is still needed. -/
namespace StrongRudin
open RudinABC

def EightRecords : Prop :=
  ∀ j : ℕ, 4 ≤ j → j ≤ 11 → ∀ q a : ℤ, 0 < q → Squarefree (Int.gcd a q) →
    j+1 ≤ QZ (idx j+1) q a → q = 24 ∧ a = 1

private theorem count_mono {N M : ℕ} (le : N ≤ M) (q a : ℤ) :
    QZ N q a ≤ QZ M q a := by
  unfold QZ
  apply Finset.card_le_card
  intro i hi
  rw [mem_squareIndices] at hi ⊢
  exact ⟨hi.1.trans_le le, hi.2⟩

private theorem cover {N : ℕ} (h6 : 6 ≤ N) (h52 : N ≤ 52) :
    ∃ j, 4 ≤ j ∧ j ≤ 11 ∧ N ≤ idx j + 1 ∧ j ≤ bench N := by
  have lower := bench_lower (j := 3) (N := N) (by
    have : idx 3 = 5 := by decide
    omega)
  by_cases h : bench N ≤ 11
  · have h' : N ≤ idx (bench N) := by
      by_contra! bad
      have := bench_lower bad
      omega
    exact ⟨bench N, by omega, h, by omega, le_rfl⟩
  · have : idx 11 = 51 := by decide
    exact ⟨11, by decide, le_rfl, by omega, by omega⟩

theorem EightRecords.through (hr : EightRecords) : Through52 := by
  intro N h6 h52
  obtain ⟨j,lo,hi,hn,hb⟩ := cover h6 h52
  have positive (q a : ℤ) (hq : 0 < q) : QZ N q a ≤ bench N := by
    by_contra! bad
    have ne : (squareIndices N q a).Nonempty := Finset.card_pos.mp
      (show 0 < QZ N q a by omega)
    obtain ⟨L,Q,A,hlen,hQ,hcop,he⟩ := normalize_positive N q a hq ne
    have hsf : Squarefree (Int.gcd A Q) := by
      rw [Int.isCoprime_iff_gcd_eq_one.mp hcop]
      exact squarefree_one
    have hu := count_mono (hlen.trans hn) Q A
    obtain ⟨rfl,rfl⟩ := hr j lo hi Q A hQ hsf (by omega)
    have hh : QZ L 24 1 ≤ bench N := bench_mono hlen
    omega
  intro q a hq
  rcases lt_or_gt_of_ne hq with lt|gt
  · rw [← reverse_QZ]
    exact positive _ _ (by omega)
  · exact positive _ _ gt

theorem EightRecords.unique (hr : EightRecords) : Unique52 := by
  intro N hN hrec q a hp hs he
  obtain ⟨hn,j,rfl⟩ := (record_iff N).mp hrec
  have lo : 4 ≤ j := by
    by_contra! bad
    have := idx_strict.monotone (show j ≤ 3 by omega)
    have : idx 3 = 5 := by decide
    omega
  have hi : j ≤ 11 := by
    by_contra! bad
    have := idx_strict.monotone (show 12 ≤ j by omega)
    have : idx 12 = 57 := by decide
    omega
  exact hr j lo hi q a hp hs (he.symm ▸ bench_lower (j := j) (by omega))

theorem eightRecords_iff : EightRecords ↔ Through52 ∧ Unique52 := by
  refine ⟨fun h => ⟨h.through,h.unique⟩,?_⟩
  rintro ⟨hs,hu⟩ j lo hi q a hp sf count
  have hl := idx_strict.monotone lo
  have hh := idx_strict.monotone hi
  have h4 : idx 4 = 7 := by decide
  have h11 : idx 11 = 51 := by decide
  have recd : Record (idx j+1) :=
    (record_iff _).mpr ⟨by omega,j,rfl⟩
  apply hu _ (by omega) recd q a hp sf
  refine le_antisymm (hs _ (by omega) (by omega) q a hp.ne') ?_
  exact (bench_le (j := j+1) (show idx j+1 ≤ idx (j+1) from
    idx_strict (Nat.lt_succ_self j))).trans count

theorem strong_and_super_of_records (base : EightRecords)
    (early : Certificate 12 (fun _ => 155))
    (windows : Certificate 20 (fun i => 101*i) (Search.select Search.leaves))
    (det : Determinant) (upper : Upper) :
    Claim ∧ SuperClaim :=
  strong_and_super_of_bounds base.through base.unique early windows det upper

end StrongRudin
