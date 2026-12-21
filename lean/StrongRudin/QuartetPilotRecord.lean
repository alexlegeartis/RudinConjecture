import StrongRudin.QuartetPilotSlope
import StrongRudin.RecordAnchorExact

namespace StrongRudin.Quartet.Abscissa

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1000000 in
theorem pilot_record_anchor_false : ∀ j : Fin 8,
    RecordBlock.checkRecordAnchor (j.val+4) 120 49 = false := by
  decide +kernel

/-- The third multiple for the pilot quartet gives no actual short
record, even though its progression passes the weaker nine-hit count
on a longer interval. Curve recurrence and signed slope are explicit. -/
theorem pilot_triple_excluded_in_record
    {q a : ℤ} {n : ℕ → ℕ} {j i : ℕ}
    (C : RecordBlock.Candidate j q a n) (hi : i≤j)
    {e : ℤ} {x : ℕ → ℚ} (law : Law 2 9 20 x) (sign : e=1 ∨ e = -1)
    (rel : ((a+q*(n i:ℤ):ℤ):ℚ)*(x 3-2) = 22*((e*q:ℤ):ℚ)) : False := by
  let b := a+q*(n i:ℤ)
  have bsq : IsSquare b := by simpa only [add_comm] using C.hit i hi
  have bn : 0≤b := by
    obtain ⟨z,hz⟩ := bsq
    rw [hz]
    exact mul_self_nonneg z
  have bc : IsCoprime b q := C.primitive.add_mul_left_left (n i)
  obtain ⟨hq,hb⟩ := pilot_triple_slope C.positive bn bc law sign rel
  have pass := C.checkRecordAnchor_required hi
  change RecordBlock.checkRecordAnchor j q b = true at pass
  have bound (t : Nat) (lo : 4≤t) (up : t≤11) :
      RecordBlock.checkRecordAnchor t 120 49 = false := by
    have h := pilot_record_anchor_false ⟨t-4,by omega⟩
    simpa only [Nat.sub_add_cancel lo] using h
  rw [hq,hb,bound j C.lo C.hi] at pass
  contradiction

end StrongRudin.Quartet.Abscissa

#print axioms StrongRudin.Quartet.Abscissa.pilot_triple_excluded_in_record
