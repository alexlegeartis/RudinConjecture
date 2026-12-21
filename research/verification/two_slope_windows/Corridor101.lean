import WindowTests

namespace StrongRudin.WindowTests

private theorem mark_head :
    marks.all (fun p => decide (0<p.length ∧ p[0]?.getD 0<96)) = true :=
  by decide +kernel

/-- A first gap at least 96 rules out two tests immediately.
The verifier on this oriented branch only needs the shortness test. -/
theorem local_of_wide_first {w : Nat → Nat}
    (zero : w 0=0) (first : 96≤w 1) (short : Short w) : Local w := by
  refine ⟨short,?_,Or.inl ⟨1,by decide,by decide,by simpa using first⟩⟩
  intro mark
  obtain ⟨p,hp,_,hm⟩ := mark
  have e := List.all_eq_true.mp mark_head p hp
  have data : 0<p.length ∧ p[0]?.getD 0<96 := of_decide_eq_true e
  have top := hm 0 data.1
  simp only [Nat.zero_add,zero] at top
  omega

/-- With a fourth offset at least 258, even the shortness test is
automatic through i=9. A first violation must be later. -/
theorem shortness_initial_corridor {w : Nat → Nat}
    (third : 258≤w 3) (inc : ∀ i, i<20 → w i<w (i+1)) :
    ∀ i, i≤9 → 96*i≤600+w i := by
  have t : ∀ j, j≤17 → w 3+j≤w (3+j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro h
      have lt := inc (3+j) (by omega)
      have le := ih (by omega)
      rw [show 3+(j+1)=3+j+1 by omega]
      omega
  intro i hi
  by_cases h : i<3
  · omega
  · have z := t (i-3) (by omega)
    rw [show 3+(i-3)=i by omega] at z
    omega

def witness296 : List Nat :=
  [0,101,102,296,404,505,603,705,801,907,1009,1110,1211,1309,1414,1515,1612,1715,1815,1914,2018]

theorem recorded_control_passes_new_tests : test (offsets witness296)=true := by decide +kernel

theorem recorded_control_reversed_not_valid :
    ¬Valid (fun i => offsets witness296 20-offsets witness296 (20-i)) := by
  intro valid
  have h := valid 1 (by decide)
  exact (by decide +kernel : ¬(offsets witness296 20-offsets witness296 (20-1)≤101*1)) h

end StrongRudin.WindowTests

#print axioms StrongRudin.WindowTests.local_of_wide_first
#print axioms StrongRudin.WindowTests.shortness_initial_corridor
#print axioms StrongRudin.WindowTests.recorded_control_passes_new_tests
#print axioms StrongRudin.WindowTests.recorded_control_reversed_not_valid
