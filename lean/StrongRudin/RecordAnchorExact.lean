import StrongRudin.RecordBlocks
import StrongRudin.Anchor

namespace StrongRudin.RecordBlock
open RudinABC Finset

/-- The reconstructed origin is d-qℓ; scan precisely indices 0 through idx j. -/
def anchorSquares (j : ℕ) (q d : ℤ) (ℓ : ℕ) : Finset ℕ :=
  (range (idx j+1)).filter fun k : ℕ => Anchor.isSq (q*(k:ℤ)+(d-q*(ℓ:ℤ)))

def checkRecordAnchor (j : ℕ) (q d : ℤ) : Bool :=
  decide (4 ≤ j ∧ j ≤ 11) &&
    (List.range (idx j+1)).any fun ℓ => decide (j+1 ≤ (anchorSquares j q d ℓ).card)

theorem anchorSquares_exact (j : ℕ) (q d : ℤ) (ℓ : ℕ) :
    anchorSquares j q d ℓ = squareIndices (idx j+1) q (d-q*(ℓ:ℤ)) := by
  ext k
  unfold anchorSquares
  rw [mem_filter,mem_range,Anchor.isSq_iff,mem_squareIndices]

/-- Every actual anchor has the exact record hit count at its actual
offset, not only after searching over some unrelated origin. -/
theorem Candidate.recordAnchor_at {j : ℕ} {q a : ℤ} {n : ℕ → ℕ}
    (C : Candidate j q a n) {i : ℕ} (hi : i≤j) :
    n i ≤ idx j ∧ j+1 ≤ (anchorSquares j q (a+q*(n i:ℤ)) (n i)).card := by
  have ble (k : ℕ) (hk : k≤j) : n k≤ idx j := by
    rcases hk.eq_or_lt with he | hl
    · exact he ▸ C.span
    · exact (C.inc k j hl le_rfl).le.trans C.span
  refine ⟨ble i hi,?_⟩
  have he : (a+q*(n i:ℤ))-q*(n i:ℤ)=a := by ring
  rw [anchorSquares_exact,he]
  have into : Set.MapsTo n (range (j+1)) (squareIndices (idx j+1) q a) := by
    intro k hk
    have hk' : k≤j := Nat.le_of_lt_succ (mem_range.mp hk)
    exact (mem_squareIndices ..).mpr ⟨Nat.lt_succ_of_le (ble k hk'),C.hit k hk'⟩
  have inj : Set.InjOn n (range (j+1)) := by
    intro k hk l hl eql
    have hk' : k≤j := Nat.le_of_lt_succ (mem_range.mp hk)
    have hl' : l≤j := Nat.le_of_lt_succ (mem_range.mp hl)
    exact le_antisymm (le_of_not_gt fun h => (C.inc l k h hk').ne eql.symm)
      (le_of_not_gt fun h => (C.inc k l h hl').ne eql)
  have h := card_le_card_of_injOn n into inj
  simpa only [card_range] using h

theorem Candidate.checkRecordAnchor_required {j : ℕ} {q a : ℤ} {n : ℕ → ℕ}
    (C : Candidate j q a n) {i : ℕ} (hi : i≤j) :
    checkRecordAnchor j q (a+q*(n i:ℤ))=true := by
  obtain ⟨hb,hc⟩ := C.recordAnchor_at hi
  unfold checkRecordAnchor
  exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨C.lo,C.hi⟩,
    List.any_eq_true.mpr ⟨n i,List.mem_range.mpr (Nat.lt_succ_of_le hb),
      decide_eq_true hc⟩⟩

theorem checkRecordAnchor_iff {j : ℕ} {q d : ℤ} :
    checkRecordAnchor j q d = true ↔
      (4 ≤ j ∧ j ≤ 11) ∧ ∃ ℓ ≤ idx j, j+1 ≤ QZ (idx j+1) q (d-q*(ℓ:ℤ)) := by
  unfold checkRecordAnchor
  rw [Bool.and_eq_true_iff, decide_eq_true_eq, List.any_eq_true]
  simp only [List.mem_range, Nat.lt_succ_iff, decide_eq_true_eq, anchorSquares_exact, QZ]

#print axioms checkRecordAnchor_iff
#print axioms Candidate.checkRecordAnchor_required
end StrongRudin.RecordBlock
