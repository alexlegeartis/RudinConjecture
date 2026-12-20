import StrongRudin.Checker

/-! One witness per remaining list. The geometry and list membership
can be checked in the kernel independently of the elliptic arithmetic.
The selector receives the reversed list, as in Search.empty. -/
namespace StrongRudin.Search

structure Witness where
  offsets : List Nat
  quartet : Nat × Nat × Nat × Nat
  shape : Shape

def bounds (i x : Nat) : List Nat → Bool
  | [] => decide (i = 21)
  | y::ys => decide (x < y ∧ y ≤ 101*i) && bounds (i+1) y ys

def valid (w : Witness) : Bool :=
  let window := match w.offsets with
    | 0::xs => bounds 1 0 xs
    | _ => false
  window && decide (1212 < w.shape.2.2 ∧ 64 < w.shape.1) &&
    finish (lookup (fun s => decide (s ≠ w.shape))) (fun _ => w.quartet) w.offsets.reverse

def select : List Witness → Pick
  | [], _ => (0,0,0,0)
  | w::ws, p => if p = w.offsets.reverse then w.quartet else select ws p

theorem witness_sound (w : Witness) (keep : Shape → Bool)
    (hv : valid w = true) (hk : keep w.shape = false) :
    finish (lookup keep) (fun _ => w.quartet) w.offsets.reverse = true := by
  obtain ⟨xs,⟨a,b,c,d⟩,s⟩ := w
  have test := (Bool.and_eq_true_iff.mp hv).2
  simp only [finish,lookup,Bool.and_eq_true_iff,Bool.not_eq_true',decide_eq_false_iff_not,
    Decidable.not_not] at test ⊢
  exact ⟨test.1, by rw [test.2]; exact hk⟩

/-- No trust in the selector is needed. For each listed prefix a proof
of just its recorded shape exclusion suffices to close the leaf. -/
theorem select_sound {ws : List Witness} {keep : Shape → Bool}
    (pass : ws.all valid = true) (exclude : ∀ w ∈ ws, keep w.shape = false)
    {w : Witness} (mem : w ∈ ws) :
    finish (lookup keep) (select ws) w.offsets.reverse = true := by
  induction ws with
  | nil => simp at mem
  | cons u us ih =>
    have head := witness_sound u keep (List.all_eq_true.mp pass u (by simp)) (exclude u (by simp))
    by_cases eq : w.offsets.reverse = u.offsets.reverse
    · rw [eq]
      simpa only [finish,select,if_true] using head
    · have rest : us.all valid = true := (Bool.and_eq_true_iff.mp pass).2
      have member : w ∈ us := (List.mem_cons.mp mem).resolve_left (fun h => eq (h ▸ rfl))
      have result := ih rest (fun v hv => exclude v (List.mem_cons_of_mem _ hv)) member
      simpa only [finish,select,if_neg eq] using result

end StrongRudin.Search
