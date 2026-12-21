import Lean
set_option warningAsError true
namespace StrongRudin.RudinStableClipping

def clip (h c : Int) : Int := min h c
def gap (h c : Int) : Int := h - clip h c
def delta (l h c : Int) : Int :=
  if l < c ∧ c < h then (c-l)*(h-c) else 0
def step (l h c d : Int) : Int :=
  (clip h c - clip l c) * (gap l d + gap h d) +
  (clip h d - clip l d) * (gap l c + gap h c)

theorem trapezoid (l h c : Int) (hle : l ≤ h) :
    (l+h)*(clip h c-clip l c) =
      clip h c * clip h c - clip l c * clip l c + delta l h c := by
  simp only [clip, delta]
  by_cases h₁ : c ≤ l
  · rw [Int.min_eq_right h₁, Int.min_eq_right (Int.le_trans h₁ hle)]
    have hn : ¬ (l < c ∧ c < h) := by omega
    simp [hn]
  · by_cases h₂ : h ≤ c
    · rw [Int.min_eq_left h₂, Int.min_eq_left (Int.le_trans hle h₂)]
      have hn : ¬ (l < c ∧ c < h) := by omega
      simp only [hn, if_false]
      grind
    · have h₃ : l < c ∧ c < h := by omega
      rw [Int.min_eq_right (Int.le_of_lt h₃.2), Int.min_eq_left (Int.le_of_lt h₃.1), if_pos h₃]
      grind

def energy (h c d : Int) : Int :=
  (clip h c-clip h d)*(clip h c-clip h d)

theorem step_eq (l h c d : Int) (hle : l ≤ h) :
    step l h c d = energy h c d - energy l c d + delta l h c + delta l h d := by
  have hc := trapezoid l h c hle
  have hd := trapezoid l h d hle
  simp only [step, gap, energy]
  grind

def sumPrefix (f : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => sumPrefix f n + f n

theorem telescope (H : Nat → Int) (mon : ∀ j, H j ≤ H (j+1))
    (c d : Int) (n : Nat) :
    sumPrefix (fun j => step (H j) (H (j+1)) c d) n =
      energy (H n) c d - energy (H 0) c d +
        sumPrefix (fun j => delta (H j) (H (j+1)) c + delta (H j) (H (j+1)) d) n := by
  induction n with
  | zero => simp [sumPrefix]
  | succ n ih =>
    simp only [sumPrefix]
    rw [ih, step_eq _ _ _ _ (mon n)]
    omega

theorem full_mesh_identity (H : Nat → Int) (mon : ∀ j, H j ≤ H (j+1))
    (hzero : H 0 = 0) (c d : Int) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (n : Nat) (hcn : c ≤ H n) (hdn : d ≤ H n) :
    sumPrefix (fun j => step (H j) (H (j+1)) c d) n =
      (c-d)*(c-d) +
        sumPrefix (fun j => delta (H j) (H (j+1)) c + delta (H j) (H (j+1)) d) n := by
  rw [telescope H mon, hzero]
  simp [energy, clip, Int.min_eq_left hc, Int.min_eq_left hd, Int.min_eq_right hcn, Int.min_eq_right hdn]

theorem delta_bounds (l h c : Int) : 0 ≤ delta l h c ∧
    4 * delta l h c ≤ (h-l)*(h-l) := by
  unfold delta
  split <;> rename_i hcond
  · have h1 : 0 ≤ c-l := by omega
    have h2 : 0 ≤ h-c := by omega
    have h3 := Int.mul_nonneg h1 h2
    have h4 := Int.sq_nonneg (h+l-2*c)
    grind
  · have h4 := Int.sq_nonneg (h-l)
    simpa [Int.pow_succ] using h4
theorem delta_zero_of_right (l h c : Int) (hc : h ≤ c) :
    delta l h c = 0 := by
  have hn : ¬ (l < c ∧ c < h) := by omega
  simp [delta, hn]

theorem delta_prefix_zero (H : Nat → Int) (mon : ∀ j, H j ≤ H (j+1))
    (c : Int) (n : Nat) (hc : H n ≤ c) :
    sumPrefix (fun j => delta (H j) (H (j+1)) c) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sumPrefix, ih (Int.le_trans (mon n) hc), delta_zero_of_right _ _ _ hc]
    rfl

theorem delta_prefix_cap (H : Nat → Int) (mon : ∀ j, H j ≤ H (j+1))
    (c D : Int) (hD : 0 ≤ D) (steps : ∀ j, H (j+1)-H j ≤ D)
    (n : Nat) :
    0 ≤ sumPrefix (fun j => delta (H j) (H (j+1)) c) n ∧
    4 * sumPrefix (fun j => delta (H j) (H (j+1)) c) n ≤ D*D := by
  induction n with
  | zero =>
    simp [sumPrefix, Int.mul_nonneg hD hD]
  | succ n ih =>
    rw [sumPrefix]
    by_cases hs : H n < c ∧ c < H (n+1)
    · rw [delta_prefix_zero H mon c n (Int.le_of_lt hs.1), Int.zero_add]
      obtain ⟨hlo,hhi⟩ := delta_bounds (H n) (H (n+1)) c
      have hg : 0 ≤ H (n+1)-H n := by have hm := mon n; omega
      have hu := steps n
      have hm := Int.mul_nonneg (show 0 ≤ D-(H (n+1)-H n) by omega)
        (show 0 ≤ D+(H (n+1)-H n) by omega)
      constructor
      · exact hlo
      · grind
    · simp only [delta, hs, if_false, Int.add_zero]
      exact ih
theorem mesh_total_remainder_cap (H : Nat → Int) (mon : ∀ j, H j ≤ H (j+1))
    (D : Int) (hD : 0 ≤ D) (steps : ∀ j, H (j+1)-H j ≤ D)
    (C E : Nat → Int) (rounds m : Nat) :
    let rem := sumPrefix (fun x =>
        sumPrefix (fun j => delta (H j) (H (j+1)) (C x)) rounds +
        sumPrefix (fun j => delta (H j) (H (j+1)) (E x)) rounds) m
    0 ≤ rem ∧ 2 * rem ≤ (m : Int)*D*D := by
  dsimp
  induction m with
  | zero => simp [sumPrefix]
  | succ m ih =>
    obtain ⟨hC,hC'⟩ := delta_prefix_cap H mon (C m) D hD steps rounds
    obtain ⟨hE,hE'⟩ := delta_prefix_cap H mon (E m) D hD steps rounds
    simp only [sumPrefix, Int.natCast_succ]
    constructor
    · omega
    · have h := ih.2
      grind
end StrongRudin.RudinStableClipping
