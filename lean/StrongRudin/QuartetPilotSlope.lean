import StrongRudin.Abscissa
import StrongRudin.Anchor

namespace StrongRudin.Quartet.Abscissa

/-- The two geometric premises remain explicit: the actual abscissa
recurrence on this curve and the signed slope for the proposed multiple.
If they hold, that multiple cannot pass an actual shortest-window
anchor. Here only the recovery of the slope is proved. -/
theorem pilot_triple_slope {q b e : ℤ} {x : ℕ → ℚ}
    (hq : 0 < q) (hb : 0 ≤ b) (cop : IsCoprime b q)
    (law : Law 2 9 20 x) (sign : e=1 ∨ e = -1)
    (rel : (b:ℚ)*(x 3-2) = 22*((e*q:ℤ):ℚ))
    : q = 120 ∧ b = 49 := by
  have h := represents law 3 (by decide)
  have eq : (value (2:ℚ) 9 20 3).1 = (2738/49:ℚ)*(value (2:ℚ) 9 20 3).2 := by
    decide +kernel
  have den : (value (2:ℚ) 9 20 3).2 ≠ 0 := by decide +kernel
  have hx : x 3 = 2738/49 := mul_right_cancel₀ den (h.symm.trans eq)
  rw [hx] at rel
  have hq' : (0:ℚ) < (q:ℚ) := by exact_mod_cast hq
  have hb' : (0:ℚ) ≤ (b:ℚ) := by exact_mod_cast hb
  rcases sign with rfl | rfl
  · push_cast at rel
    have hrat : (120:ℚ)*b = q*(49:ℚ) := by linarith
    have hint : (120:ℤ)*b = q*(49:ℤ) := by exact_mod_cast hrat
    have c : IsCoprime (49:ℤ) 120 := ⟨49,-20,by norm_num⟩
    obtain ⟨he,he'⟩ := Anchor.recover hq (by norm_num : (0:ℤ)<120) cop c hint
    exact ⟨he.symm,he'.symm⟩
  · exfalso
    push_cast at rel
    linarith

end StrongRudin.Quartet.Abscissa

#print axioms StrongRudin.Quartet.Abscissa.pilot_triple_slope
