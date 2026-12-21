import StrongRudin.FixedPivotSharedWindow

namespace StrongRudin.FixedPivot
open Real

/-- The local proof may start with positive integral roots, since each
progression term is positive. The roots are kept in the original order. -/
theorem positiveRoots {q a : ℤ} (hq : 0 < q) (ha : 0 < a) {n : Fin 5 → ℕ}
    (hs : ∀ i, IsSquare (q*n i+a)) :
    ∃ x : Fin 5 → ℤ, (∀ i, 0 < x i) ∧ ∀ i, (x i)^2 = a+q*n i := by
  have H (i : Fin 5) : ∃ b : ℤ, 0 < b ∧ b^2 = a+q*n i := by
    obtain ⟨b,hb⟩ := hs i
    have hterm : 0 < q*(n i:ℤ)+a :=
      add_pos_of_nonneg_of_pos (mul_nonneg hq.le (Int.natCast_nonneg _)) ha
    have hb0 : b ≠ 0 := by
      intro z
      simp [hb,z] at hterm
    refine ⟨|b|,abs_pos.mpr hb0,?_⟩
    rw [sq_abs,pow_two,add_comm,hb]
  choose x hx hhit using H
  exact ⟨x,hx,hhit⟩

/-- Turn local inequalities for actual positive roots into the precise
input accepted by the two joint Rudin theorems. -/
theorem estimates_of_positiveRoots
    (solver : ∀ {q a : ℤ}, 0 < q → 0 < a → IsCoprime a q → 8 ∣ q →
      ∀ {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}, StrictMono n → (∀ i, 0 < x i) →
        (∀ i, (x i)^2 = a+q*n i) →
        let M := progressionLogRoot q a (n 4)
        let O := log (oddComplement (windowProductNat n))
        let R := pivotLog (fun i => n i)
        ∃ B G : ℝ, G+B+M+(O-R)/12 ≤ 2*value q a n-0.7 ∧
          0.021*(M-R/2)-3*O/8-R/8 ≤ G ∧ -(17/4)*log 2 ≤ B) :
    Estimates := by
  intro q a hq ha cp dv n hn hit
  obtain ⟨x,hx,hxq⟩ := positiveRoots hq ha hit
  exact solver hq ha cp dv hn hx hxq

end StrongRudin.FixedPivot

#print axioms StrongRudin.FixedPivot.positiveRoots
#print axioms StrongRudin.FixedPivot.estimates_of_positiveRoots
