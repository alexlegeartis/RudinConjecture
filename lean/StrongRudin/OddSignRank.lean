import StrongRudin.SpanningRank
import Mathlib.Data.Fintype.Option

/-! The passage from the two pair-distance inequalities to the dimension
of the span of the odd sign columns. No matrix spectral theorem is needed. -/
namespace StrongRudin
open Real Finset

/-- Center the upper and lower bounds using the same shift. Here B=H+Y,
x is a normalized sum of two roots and y their normalized distance. -/
theorem centered_entry {G B Y x y : ℝ} (hb : 0 < B) (hy : 0 < Y)
    (px : 0 < x) (py : 0 < y) (hx : x ≤ 2*√B) (hd : y ≤ Y/√B)
    (lo : -2*log x ≤ G) (hi : G ≤ 2*log y) :
    |G + log (2*B/Y)| ≤ log (2*Y) := by
  have h1 := log_le_log px hx
  have h2 := log_le_log py hd
  rw [log_mul (by norm_num) (by positivity), log_sqrt hb.le] at h1
  rw [log_div hy.ne' (by positivity), log_sqrt hb.le] at h2
  rw [log_div (by positivity) hy.ne', log_mul (by norm_num) hb.ne',
    log_mul (by norm_num) hy.ne', abs_le]
  constructor <;> linarith

/-- Any family spanning the odd part of G has at least K-5 members.
The two extra generators account for the shift and the dyadic column. -/
theorem odd_sign_rank {ι : Type} [Fintype ι] {K s : ℕ} {M L Y : ℝ}
    (hk : 249 ≤ K) (hks : K ≤ 8*s) (size : Fintype.card ι + 1 ≤ s)
    (hY : Y = 3*(K:ℝ)^2/8)
    (hm : (s:ℝ)*log s ≤ M) (hl : 0 ≤ L)
    (G : Fin K → Fin K → ℝ) (dyad : Fin K → ℝ) (v : ι → Fin K → ℝ)
    (diag : ∀ i, G i i = M)
    (off : ∀ i j, i ≠ j → |G i j + L| ≤ log (2*Y))
    (span : ∀ j, ∃ (a : ℝ) (c : ι → ℝ), ∀ i,
      G i j = a * dyad i + ∑ t, c t * v t i) :
    K ≤ Fintype.card ι + 5 := by
  have hpos : 0 < K := by omega
  have kp : (0:ℝ) < K := by exact_mod_cast hpos
  let F := fun i j => (G i j + L)/(K:ℝ)
  let V : Option (Option ι) → Fin K → ℝ :=
    fun z => z.elim (fun _ => 1) (fun y => y.elim dyad v)
  have columns (j : Fin K) : ∃ c : Option (Option ι) → ℝ, ∀ i,
      F i j = ∑ a, c a * V a i := by
    obtain ⟨a,c,hc⟩ := span j
    refine ⟨fun z => z.elim (L/K) (fun y => y.elim (a/K) (fun t => c t/K)), ?_⟩
    intro i
    simp only [F, hc, Fintype.sum_option, V, Option.elim_none, Option.elim_some]
    have aux : (∑ t, c t / (K:ℝ) * v t i) = (∑ t, c t * v t i)/(K:ℝ) := by
      simp only [div_eq_mul_inv, sum_mul]
      exact sum_congr rfl fun t _ => by ring
    rw [aux]
    ring
  have small : Fintype.card (Option (Option ι)) ≤ s+1 := by
    simp only [Fintype.card_option]
    omega
  have hD : log (2*Y) = 2*log K - (2*log 2-log 3) := by
    rw [hY, show (2:ℝ)*(3*(K:ℝ)^2/8) = 3*K^2/2^2 by ring,
      log_div (by positivity) (by positivity), log_mul (by norm_num) (by positivity),
      log_pow, log_pow]
    norm_num
    ring
  have hμ : (s:ℝ)*log s ≤ (K:ℝ)*((M+L)/K) := by
    rw [mul_div_cancel₀ _ kp.ne']
    linarith
  have near (i j : Fin K) (ne : i ≠ j) : |F i j| ≤ log (2*Y)/(K:ℝ) := by
    dsimp [F]
    rw [abs_div, abs_of_pos kp]
    exact div_le_div_of_nonneg_right (off i j ne) kp.le
  have h := rank_from_spanning hk hks hD hμ F (fun i => by simp [F,diag])
    near V columns small
  simp only [Fintype.card_option] at h
  omega

end StrongRudin
