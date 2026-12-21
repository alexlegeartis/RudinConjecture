import Lean
namespace StrongRudin.Quartet.Residues

/-- No nonzero-support collision away from the three differences, using only
the prime cancellation law and the primitive no-common-divisor condition. -/
theorem outsideDifferencesSupportCore (p x z u v : Int)
    (primeMul : ∀ a b : Int, p ∣ a*b → p ∣ a ∨ p ∣ b)
    (primitive : ¬ (p ∣ x ∧ p ∣ z))
    (hu : ¬ p ∣ u) (hv : ¬ p ∣ v) (hd : ¬ p ∣ v-u) :
    (¬ (p ∣ x ∧ p ∣ x+u*z^2)) ∧
    (¬ (p ∣ x ∧ p ∣ x+v*z^2)) ∧
    (¬ (p ∣ x+u*z^2 ∧ p ∣ x+v*z^2)) := by
  have dz {a : Int} (h : ¬ p ∣ a) (ha : p ∣ a*z^2) : p ∣ z := by
    have hzz := (primeMul _ _ ha).resolve_left h
    rw [Int.pow_succ, Int.pow_one] at hzz
    exact (primeMul _ _ hzz).elim id id
  have noBoth (a : Int) (ha : ¬ p ∣ a) : ¬ (p ∣ x ∧ p ∣ x+a*z^2) := by
    rintro ⟨hx,hy⟩
    have hdiff := Int.dvd_sub hy hx
    have hdiff' : p ∣ a*z^2 := by
      rwa [Int.add_comm x, Int.add_sub_cancel] at hdiff
    exact primitive ⟨hx,dz ha hdiff'⟩
  refine ⟨noBoth u hu,noBoth v hv,?_⟩
  rintro ⟨h₁,h₂⟩
  have hdiff := Int.dvd_sub h₂ h₁
  rw [Int.add_sub_add_left, ← Int.sub_mul] at hdiff
  have hz := dz hd hdiff
  obtain ⟨m,hm⟩ := hz
  have hterm : p ∣ u*z^2 := by
    refine ⟨u*m*z,?_⟩
    calc
      u*z^2 = (u*z)*z := by rw [Int.pow_succ, Int.pow_one, Int.mul_assoc]
      _ = (u*(p*m))*z := by
        exact congrArg (fun r => (u*r)*z) hm
      _ = p*(u*m*z) := by ac_rfl
  have hx := Int.dvd_sub h₁ hterm
  rw [Int.add_sub_cancel] at hx
  exact primitive ⟨hx,⟨m,hm⟩⟩

/-- Arithmetic adapter: a square product has even total order, and outside
the exceptional primes at most one nonnegative order can be positive. -/
theorem outsideDifferencesParityCore (a b c s : Nat)
    (total : a+b+c=2*s)
    (hab : a=0 ∨ b=0) (hac : a=0 ∨ c=0) (hbc : b=0 ∨ c=0) :
    2∣a ∧ 2∣b ∧ 2∣c := by
  rcases hab with h | h <;> rcases hac with i | i <;> rcases hbc with j | j <;> omega

#print axioms outsideDifferencesSupportCore
#print axioms outsideDifferencesParityCore
end StrongRudin.Quartet.Residues
