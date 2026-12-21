import StrongRudin.SparseRowReplay

namespace StrongRudin.Search.Compact.AdaptiveTwentyoneLower
set_option Elab.async false
set_option exponentiation.threshold 4096

def cutData : List (Nat × Nat × Nat) := [
  (1, 202, 0x4000010000184000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (1, 303, 0x20001408410000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (101, 102, 0x10930904490854000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (101, 404, 0x80000000100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (102, 303, 0x240048043240001000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (102, 404, 0x102000410004000400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (201, 302, 0x9001c00208100a8000000000000000000000000000000000000000000000000000000000000000000000000000),
  (202, 303, 0x10004000000000000000000000000000000000000000000000000000000000000000000000000000000000000),
  (303, 404, 0x9000000000028000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000)
]

def rawBad : List (Nat × Nat × Nat) → Nat → Nat → Nat
  | [], _, _ => 0
  | (x,y,m)::t, b, c =>
    if x=b ∧ y=c then m ||| rawBad t b c else rawBad t b c

def over : Rows := fun b c => (2^2021-1) ^^^ rawBad cutData b c

/-- Import just the finite grouped zero-bit checks from the production table. -/
def verifyRaw (prod : Rows) : Bool :=
  cutData.all (fun (b,c,m) => (prod b c &&& m) == 0)

private theorem rawBad_attached {xs : List (Nat × Nat × Nat)} {b c d : Nat}
    (h : (rawBad xs b c).testBit d = true) :
    ∃ m, (b,c,m) ∈ xs ∧ m.testBit d = true := by
  induction xs with
  | nil => simp [rawBad] at h
  | cons x xs ih =>
    rcases x with ⟨i,j,m⟩
    by_cases hh : i=b ∧ j=c
    · obtain ⟨rfl,rfl⟩ := hh
      simp only [rawBad, and_self, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at h
      rcases h with hm | ht
      · exact ⟨m,by simp,hm⟩
      · obtain ⟨n,hn,hb⟩ := ih ht
        exact ⟨n,by simp [hn],hb⟩
    · rw [rawBad,if_neg hh] at h
      obtain ⟨n,hn,hb⟩ := ih h
      exact ⟨n,by simp [hn],hb⟩

theorem rowSub_of_verified {prod : Rows} (h : verifyRaw prod = true) :
    WindowRowSub 2020 prod over := by
  intro b c d _ _ _ dl hb
  unfold over
  rw [Nat.testBit_xor,Nat.testBit_two_pow_sub_one,decide_eq_true (by omega : d < 2021)]
  cases q : (rawBad cutData b c).testBit d
  · rfl
  · obtain ⟨m,hm,hbit⟩ := rawBad_attached q
    have eq : (prod b c &&& m) = 0 := by
      have z := List.all_eq_true.mp h (b,c,m) hm
      exact beq_iff_eq.mp z
    have read : (prod b c &&& m).testBit d = true := by
      simp only [Nat.testBit_and,hb,hbit,Bool.and_self]
    rw [eq,Nat.zero_testBit] at read
    contradiction

def start : Nat := 2^2021-2^102
def v1 (r : Rows) := advance r 102 [101,0] start
def v2 (r : Rows) := advance r 303 [102,101,0] (v1 r)
def v3 (r : Rows) := advance r 404 [303,102,101,0] (v2 r)

private theorem root_bounds {a : Nat} (h : start.testBit a = true) : 102 ≤ a ∧ a ≤ 2020 := by
  unfold start at h
  have eq : 2^102 = (2^102-1)+1 := by decide +kernel
  rw [eq, Nat.testBit_two_pow_sub_succ (x := 2^102-1) (by decide +kernel),
    Bool.and_eq_true,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at h
  by_cases t : a < 102
  · simp [t] at h
  · exact ⟨by omega,by omega⟩

private theorem at_root : StateWindow 0 2020 [101,0] start := by
  refine ⟨by simp,fun _ h => ⟨Nat.zero_le _, (root_bounds h).2⟩⟩

private theorem root_ahead : Ahead [101,0] start := by
  intro i hi d hd
  have z := (root_bounds hd).1
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
  omega

private theorem extend_win {row : Rows} {a v : Nat} {p : List Nat}
    (h : StateWindow 0 2020 p v) (bound : a≤2020) :
    StateWindow 0 2020 (a::p) (advance row a p v) := by
  exact ⟨fun i hi => (List.mem_cons.mp hi).elim
    (fun eq => by subst i; exact ⟨Nat.zero_le _,bound⟩) (h.1 i),
    fun _ hb => h.2 _ (advance_live_from_old hb).1⟩

private theorem extend_ahead {row : Rows} {a v : Nat} {p : List Nat}
    (h : ∀ i ∈ p, i≤a) : Ahead (a::p) (advance row a p v) := by
  intro i hi b hb
  have ab := (advance_live_from_old hb).2
  rcases List.mem_cons.mp hi with rfl | hi
  · exact ab
  · exact Nat.lt_of_le_of_lt (h i hi) ab

private theorem win1 (row : Rows) : StateWindow 0 2020 [102,101,0] (v1 row) :=
  extend_win at_root (by decide)
private theorem win2 (row : Rows) : StateWindow 0 2020 [303,102,101,0] (v2 row) :=
  extend_win (win1 row) (by decide)
private theorem win3 (row : Rows) : StateWindow 0 2020 [404,303,102,101,0] (v3 row) :=
  extend_win (win2 row) (by decide)
private theorem ahead1 (row : Rows) : Ahead [102,101,0] (v1 row) :=
  extend_ahead (by decide)
private theorem ahead2 (row : Rows) : Ahead [303,102,101,0] (v2 row) :=
  extend_ahead (by decide)
private theorem parent_mask_sub (prod : Rows) (checked : verifyRaw prod = true)
    (a303 : (v1 prod).testBit 303 = true) (a404 : (v2 prod).testBit 404 = true) :
    MaskSub (v3 prod) (v3 over) := by
  have R : WindowRowSub (2020-0) prod over := rowSub_of_verified checked
  have a102 : start.testBit 102 = true := by decide +kernel
  have m1 : MaskSub (v1 prod) (v1 over) := advance_maskSub_in_window R at_root
    (by decide) root_ahead a102 (MaskSub.refl _)
  have m2 : MaskSub (v2 prod) (v2 over) := advance_maskSub_in_window R (win1 prod)
    (by decide) (ahead1 prod) a303 m1
  exact advance_maskSub_in_window R (win2 prod) (by decide) (ahead2 prod) a404 m2


def lowerBand : Nat := 2^466-2^405

theorem lower_projection_empty : v3 over &&& lowerBand = 0 := by decide +kernel

private theorem lower_band_bit {a : Nat} (lo : 405≤a) (hi : a<466) :
    lowerBand.testBit a = true := by
  unfold lowerBand
  have ee : 2^405 = (2^405-1)+1 := by decide +kernel
  rw [ee, Nat.testBit_two_pow_sub_succ (x := 2^405-1) (by decide +kernel),
    Nat.testBit_two_pow_sub_one]
  simp [hi, Nat.not_lt_of_le lo]

theorem no_low_choice (prod : Rows) (checked : verifyRaw prod = true)
    (a303 : (v1 prod).testBit 303 = true) (a404 : (v2 prod).testBit 404 = true)
    {a : Nat} (hi : a < 466) (selected : (choices 101 5 15 (v3 prod)).testBit a = true) :
    False := by
  have incoming : (v3 prod).testBit a = true := by
    change (v3 prod &&&
      (2^(min 506 (choices 101 6 14 (v3 prod)).log2)-1)).testBit a = true at selected
    rw [Nat.testBit_and, Bool.and_eq_true] at selected
    exact selected.1
  have arrived : 404 < a := (advance_live_from_old
    (row := prod) (p := [303,102,101,0]) (v := v2 prod) (a := 404) incoming).2
  have hp := parent_mask_sub prod checked a303 a404 a incoming
  have hk : (v3 over &&& lowerBand).testBit a = true := by
    rw [Nat.testBit_and, Bool.and_eq_true]
    exact ⟨hp, lower_band_bit (by omega) hi⟩
  rw [lower_projection_empty,Nat.zero_testBit] at hk
  contradiction

/-- Every child of the genuine five-hit parent is excluded, conditional
only on the published finite row reads and the actual 303/404 arrival
bits. The theorem is not an exclusion of the entire 101-offset branch. -/
theorem parent_of_verified (prod : Rows)
    (lowChecked : verifyRaw prod = true)
    (midChecked : AdaptiveTwentyoneNeighbors.verifyRaw prod = true)
    (highChecked : AdaptiveTwentyone.verifyRaw prod = true)
    (a303 : (v1 prod).testBit 303 = true) (a404 : (v2 prod).testBit 404 = true) :
    walk prod 101 16 [404,303,102,101,0] (v3 prod) = true := by
  apply walk_success_of_all_children
  intro a selected
  by_cases h : 466 ≤ a
  · exact AdaptiveTwentyoneNeighbors.high_children_of_verified prod midChecked highChecked
      a303 a404 h selected
  · exact (no_low_choice prod lowChecked a303 a404 (Nat.lt_of_not_ge h) selected).elim

end StrongRudin.Search.Compact.AdaptiveTwentyoneLower

#print axioms StrongRudin.Search.Compact.AdaptiveTwentyoneLower.lower_projection_empty
#print axioms StrongRudin.Search.Compact.AdaptiveTwentyoneLower.no_low_choice
#print axioms StrongRudin.Search.Compact.AdaptiveTwentyoneLower.parent_of_verified
