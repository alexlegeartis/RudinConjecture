import StrongRudin.Parity
import StrongRudin.Search
import StrongRudin.Leaves
import StrongRudin.Anchor
import StrongRudin.Determinant

/-! Remaining mathematical inputs to the joint reduction. -/
namespace StrongRudin
open RudinABC

/-- Two distinct obligations. Each rejected quartet needs a local
arithmetic justification. The resulting Boolean search has to return true.
The selector supplies one witness for each surviving list. -/
def Certificate (last : ℕ) (bound : ℕ → ℕ)
    (pick : Search.Pick := fun _ => (0,0,0,0)) : Prop :=
  ∃ keep : Search.Shape → Bool,
    Search.check (Search.lookup keep) bound last pick = true ∧
    ∀ (q b : ℤ), 0 < q → IsCoprime b q → 8 ∣ q → q ≠ 24 → q ≤ (2:ℤ)^4000 →
    last < QZ (bound last+1) q b →
    ∀ u v w t : ℕ, u < v → v < w → w < t → t ≤ bound last →
    IsSquare (b+q*u) → IsSquare (b+q*v) → IsSquare (b+q*w) → IsSquare (b+q*t) →
    Anchor.check q (b+q*u) = true → Anchor.check q (b+q*t) = true →
    Search.lookup keep u v w t = true

/-- Translate to the first hit. The local test only needs the anchor
condition at the two possible origins of the quartet. -/
theorem Certificate.exclude {last : ℕ} {bound : ℕ → ℕ} {N K : ℕ} {q a : ℤ}
    {pick : Search.Pick} (cert : Certificate last bound pick) (h : Short N K q a) (hu : K < 249)
    (hq : q ≤ (2:ℤ)^4000) (win : HasWindow last bound N q a) : False := by
  obtain ⟨keep,pass,valid⟩ := cert
  obtain ⟨x,hits,inc,span⟩ := win
  let m := fun i => x i - x 0
  let b := a + q*x 0
  have zero : m 0 = 0 := Nat.sub_self _
  have start (i) (hi : i ≤ last) : x 0 ≤ x i := by
    cases i with
    | zero => exact le_rfl
    | succ i => exact (inc 0 (i+1) (by omega) hi).le
  have mono (i j) (lt : i < j) (hj : j ≤ last) : m i < m j := by
    have := start i (by omega)
    have := inc i j lt hj
    dsimp [m]; omega
  have bd (i) (hi : i ≤ last) : m i ≤ bound i := Nat.sub_le_iff_le_add'.mpr (span i hi)
  have upper (i) (hi : i ≤ last) : m i ≤ bound last := by
    rcases hi.eq_or_lt with rfl|lt
    · exact bd i le_rfl
    · exact (mono i last lt le_rfl).le.trans (bd last le_rfl)
  have val (i) (hi : i ≤ last) : b + q*m i = a + q*x i := by
    dsimp [b,m]; rw [Nat.cast_sub (start i hi)]; ring
  have sq (i) (hi : i ≤ last) : IsSquare (b + q*m i) := by
    rw [val i hi,add_comm]
    exact ((mem_squareIndices ..).mp (hits i hi)).2
  have check (i) (hi : i ≤ last) : Anchor.check q (b + q*m i) = true := by
    rw [val i hi]
    exact Anchor.check_required h h.eight hu (hits i hi) h.positive
      (h.primitive.add_mul_left_left (x i)) rfl
  have count : last < QZ (bound last+1) q b := by
    have into : Set.MapsTo m (Finset.range (last+1)) (squareIndices (bound last+1) q b) := by
      intro i hi
      have il := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      exact (mem_squareIndices ..).mpr ⟨Nat.lt_succ_of_le (upper i il),by rw [add_comm]; exact sq i il⟩
    have inj : Set.InjOn m (Finset.range (last+1)) := by
      intro i hi j hj e
      have il := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have jl := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact le_antisymm (le_of_not_gt fun lt => (mono j i lt il).ne e.symm)
        (le_of_not_gt fun lt => (mono i j lt jl).ne e)
    have := Finset.card_le_card_of_injOn m into inj
    rw [Finset.card_range] at this
    exact this
  refine Search.check_sound zero mono bd ?_ pass
  intro i j k l ij jk kl hl
  exact valid q b h.positive (h.primitive.add_mul_left_left (x 0)) h.eight h.ne24 hq count
    _ _ _ _ (mono i j ij (by omega)) (mono j k jk (by omega)) (mono k l kl hl) (upper l hl)
    (sq i (by omega)) (sq j (by omega)) (sq k (by omega)) (sq l hl) (check i (by omega)) (check l hl)

/-- Construct a nonzero minor with the two bounds of Section 5.
The numerical contradiction is proved in StrongRudin.Determinant. -/
def Determinant : Prop :=
  ∀ N K q a, Short N K q a → 8 ∣ q → 249 ≤ K →
    ∃ (S : Finset ℕ) (D : ℤ), OddPrimes S ∧ S.card = K-11 ∧ D ≠ 0 ∧
      divisibilityBound K S ≤ Real.log |(D:ℝ)| ∧
      Real.log |(D:ℝ)| ≤ hadamardBound K (Real.log q)

/-- The spectral estimate after averaging over windows, before the linear bound. -/
def Upper : Prop :=
  ∀ N K q a, Short N K q a → 8 ∣ q →
    0.021 * Real.log q / 2 ≤ windowRate K

/-- Both conjectures share the same six mathematical inputs. -/
theorem strong_and_super_of_bounds (hs : Through52) (hu : Unique52)
    (early : Certificate 12 (fun _ => 155))
    (windows : Certificate 20 (fun i => 101*i) (Search.select Search.leaves))
    (det : Determinant) (upper : Upper) : Claim ∧ SuperClaim := by
  apply from_short hs hu
  intro N K q a h
  have h8 := h.eight
  have hU := spectral_envelope (K := (K:ℝ)) (by exact_mod_cast h.many) (upper N K q a h h8)
  by_cases hk : 249 ≤ K
  · have hk' : (249:ℝ) ≤ K := by exact_mod_cast hk
    rw [max_eq_left hk'] at hU
    obtain ⟨S, D, hp, hc, _, hl, hr⟩ := det N K q a h h8 hk
    exact (determinant_gap hk hU hp hc).not_ge (hl.trans hr)
  have hk' : (K:ℝ) ≤ 249 := by exact_mod_cast (show K ≤ 249 by omega)
  rw [max_eq_right hk'] at hU
  have hq := step_cap hU
  by_cases he : K ≤ 21
  · exact early.exclude h (by omega) hq (small_window h he)
  · exact windows.exclude h (by omega) hq (window_of_short h (by omega) (by omega))

end StrongRudin
