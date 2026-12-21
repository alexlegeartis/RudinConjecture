import Lean
import Archive90
import StrongRudin.ShapeLift

namespace StrongRudin.SortedSigns

def first21 (x : Nat → Nat) : List Nat :=
  List.ofFn (n := 21) (fun i => x i.val)

theorem fits_first21 {s : Nat} {x : Nat → Nat}
    (bound : ∀ i≤20, x i ≤ s*i) : fits s (first21 x) = true := by
  rw [fits, List.all_eq_true]
  intro w hw
  have h := List.mem_zipIdx_iff_getElem?.mp hw
  obtain ⟨w,i⟩ := w
  change (first21 x)[i]? = some w at h
  obtain ⟨hr,he⟩ := List.getElem?_eq_some_iff.mp h
  have lt : i<21 := by simpa [first21] using hr
  have eqx : (first21 x)[i] = x i := by exact List.getElem_ofFn (h := lt)
  have heq := eqx.symm.trans he
  exact decide_eq_true (by simpa [← heq] using bound i (by omega))

theorem no_90_in_archive {x : Nat → Nat}
    (bound : ∀ i≤20, x i≤90*i) (mem : first21 x∈archive) : False := by
  have all := List.all_eq_true.mp archive90.2 (first21 x) mem
  simp [fits_first21 bound] at all

/-- Semantic composition: a complete 101-slope residual roster would
eliminate every valid 90-slope list using exactly the same rows. It
does not infer roster coverage from the roster's per-list checks. -/
theorem exclude_90_of_archive_coverage (row : StrongRudin.Search.Rows)
    (covered : ∀ x : Nat → Nat, x 0=0 →
      (∀ i j, i<j → j≤20 → x i<x j) →
      (∀ i≤20, x i≤101*i) →
      (∀ i j k l, i<j → j<k → k<l → l≤20 →
        (row (x j-x i) (x k-x i)).testBit (x l-x i)=true) →
      first21 x∈archive)
    (x : Nat → Nat) (zero : x 0=0)
    (inc : ∀ i j, i<j → j≤20 → x i<x j)
    (bound : ∀ i≤20, x i≤90*i)
    (safe : ∀ i j k l, i<j → j<k → k<l → l≤20 →
      (row (x j-x i) (x k-x i)).testBit (x l-x i)=true) : False :=
  no_90_in_archive bound (covered x zero inc
    (fun i hi => Nat.le_trans (bound i hi) (Nat.mul_le_mul_right i (by decide))) safe)

end StrongRudin.SortedSigns
#print axioms StrongRudin.SortedSigns.exclude_90_of_archive_coverage
