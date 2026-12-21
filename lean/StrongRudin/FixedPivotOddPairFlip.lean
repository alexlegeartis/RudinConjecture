import StrongRudin.FixedPivotFinitePrime
import StrongRudin.FixedPivotOddActual
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace StrongRudin.FixedPivot.OddHandoff

/-- A valuation-one incident distance rules out a positive pivot
valuation in the actual integer window. -/
theorem pivot_val_zero_of_dist_one {p : ℕ} [Fact p.Prime] {q b x D : ℤ}
    (hq : q ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) (hD : padicValInt p D = 1)
    (hc : IsCoprime b q) (hsq : x^2 = b^2-q*D) :
    padicValInt p b = 0 := by
  by_contra hn
  have hbp : 0 < padicValInt p b := Nat.pos_of_ne_zero hn
  have hpnb : (p:ℤ) ∣ b := by
    have hh := (padicValInt_dvd_iff (p:=p) 1 b).mpr (Or.inr (by omega))
    simpa using hh
  have hq0 : padicValInt p q = 0 := by
    by_contra hh
    have hpq : (p:ℤ) ∣ q := by
      have h := (padicValInt_dvd_iff (p:=p) 1 q).mpr (Or.inr (by omega))
      simpa using h
    obtain ⟨u,v,h⟩ := hc
    have h1 : (p:ℤ) ∣ 1 := h ▸ dvd_add (dvd_mul_of_dvd_right hpnb u) (dvd_mul_of_dvd_right hpq v)
    exact (Fact.out : p.Prime).not_dvd_one (by exact_mod_cast h1)
  have hDn : D ≠ 0 := by intro e; simp [e] at hD
  have hsq' : (x:ℚ)^2 = (b:ℚ)^2 + (-(q:ℚ)*(D:ℚ)) := by
    exact_mod_cast (show x^2 = b^2 + (-q)*D by linarith only [hsq])
  have hB : padicValRat p ((b:ℚ)^2) = (2:ℤ)*padicValInt p b := by
    rw [padicValRat.pow,padicValRat.of_int]
    rfl
  have hT : padicValRat p (-(q:ℚ)*(D:ℚ)) = 1 := by
    rw [padicValRat.mul (by exact_mod_cast neg_ne_zero.mpr hq) (by exact_mod_cast hDn),
      padicValRat.neg,padicValRat.of_int,padicValRat.of_int,hq0,hD]
    norm_num
  have hR := padicValRat.add_eq_of_lt (p:=p)
    (q := -(q:ℚ)*(D:ℚ)) (r := (b:ℚ)^2)
    (by rw [add_comm,← hsq']; exact pow_ne_zero _ (by exact_mod_cast hx))
    (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hq)) (by exact_mod_cast hDn))
    (pow_ne_zero _ (by exact_mod_cast hb))
    (by rw [hT,hB]; omega)
  rw [add_comm,← hsq',padicValRat.pow,padicValRat.of_int,hT] at hR
  norm_num at hR
  omega

/-- Without any tame-ramification bound, one signed value attains
the minimum of the two term exponents at an odd place. -/
theorem signed_min_exact {F : Type*} [Field F] (V : Valuation F (WithZero (Multiplicative ℤ)))
    {A B : F} (h2 : (2:F) ≠ 0) (hv2 : rawExponent V (2:F)=0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hm : A-B ≠ 0) (hp : A+B ≠ 0) :
    min (rawExponent V (A-B)) (rawExponent V (A+B)) =
      min (rawExponent V A) (rawExponent V B) := by
  have lo := rawExponent_add V hA (neg_ne_zero.mpr hB)
    (show A + -B ≠ 0 by rwa [← sub_eq_add_neg])
  rw [← sub_eq_add_neg,rawExponent_neg] at lo
  have hi := rawExponent_add V hA hB hp
  apply le_antisymm _ (le_min lo hi)
  have ha := rawExponent_add V hm hp
    (show (A-B)+(A+B) ≠ 0 by
      rw [show (A-B)+(A+B)=2*A by ring]
      exact mul_ne_zero h2 hA)
  rw [show (A-B)+(A+B)=2*A by ring,rawExponent_mul V h2 hA,hv2,zero_add] at ha
  have hb := rawExponent_add V hp (neg_ne_zero.mpr hm)
    (show (A+B)+(-(A-B)) ≠ 0 by
      rw [show (A+B)+(-(A-B))=2*B by ring]
      exact mul_ne_zero h2 hB)
  rw [show (A+B)+(-(A-B))=2*B by ring,rawExponent_mul V h2 hB,hv2,
    zero_add,rawExponent_neg,min_comm] at hb
  exact le_min ha hb

/-- An unmarked pair has integral actual signed orders: both terms
have exponents divisible by e and their signed sum is divisible by e. -/
theorem signed_exponents_integral {e A B X Y : ℤ}
    (hA : e ∣ A) (hB : e ∣ B) (hm : min X Y = min A B) (hs : e ∣ X+Y) :
    e ∣ X ∧ e ∣ Y := by
  have hmin : e ∣ min X Y := by
    rw [hm,min_def]
    split <;> assumption
  rcases le_total X Y with h | h
  · rw [min_eq_left h] at hmin
    exact ⟨hmin,by simpa using dvd_sub hs hmin⟩
  · rw [min_eq_right h] at hmin
    exact ⟨by simpa using dvd_sub hs hmin,hmin⟩

/-- Generic remainder conservation: subtract the same-residue
baseline only from its unique sign, leaving exactly g across a flip. -/
theorem pair_flip_remainders {X Y e u g : ℤ}
    (hs : X+Y=e*(2*u+g)) {same : Bool}
    (hX : (if same then e*(2*u) else 0) ≤ X)
    (hY : (if !same then e*(2*u) else 0) ≤ Y) :
    0 ≤ X-(if same then e*(2*u) else 0) ∧
    0 ≤ Y-(if !same then e*(2*u) else 0) ∧
    (X-(if same then e*(2*u) else 0)) +
      (Y-(if !same then e*(2*u) else 0)) = e*g := by
  cases same <;> simp at hX hY ⊢
  · exact ⟨hX,by omega,by nlinarith only [hs]⟩
  · exact ⟨by omega,hY,by nlinarith only [hs]⟩

/-- On the actual progressions, the total of the two signed minor
exponents is e(2u+g), without Chart A's strict inequality. -/
theorem raw_pair_total_actual {F : Type*} [Field F] [CharZero F]
    (V : Valuation F (WithZero (Multiplicative ℤ))) {p : ℕ} [Fact p.Prime] {e : ℤ}
    (vrat : ∀ r : ℚ, r ≠ 0 → rawExponent V (r:F) = e*padicValRat p r)
    {b q Di Dj : ℚ} (hb : b ≠ 0) (hg : Dj-Di ≠ 0)
    {xi xj zi zj : F} (hi : zi^2=(Di:F)) (hj : zj^2=(Dj:F))
    (hxi : xi^2=((b^2-q*Di:ℚ):F)) (hxj : xj^2=((b^2-q*Dj:ℚ):F))
    (hm : xi*zj-xj*zi ≠ 0) (hp : xi*zj+xj*zi ≠ 0) :
    rawExponent V (xi*zj-xj*zi) + rawExponent V (xi*zj+xj*zi) =
      e*(2*padicValRat p b+padicValRat p (Dj-Di)) := by
  have he : (xi*zj-xj*zi)*(xi*zj+xj*zi) = ((b^2*(Dj-Di):ℚ):F) := by
    calc
      _ = xi^2*zj^2-xj^2*zi^2 := by ring
      _ = _ := by rw [hxi,hxj,hi,hj]; push_cast; ring
  rw [← rawExponent_mul V hm hp,he,vrat _ (mul_ne_zero (pow_ne_zero _ hb) hg),
    padicValRat.mul (pow_ne_zero _ hb) hg,padicValRat.pow]
  norm_num

/-- In the one-marked case the two signs are units on every mixed
edge: one input term is a unit, and total exponent is zero. -/
theorem one_marked_pair_zero {F : Type*} [Field F]
    (V : Valuation F (WithZero (Multiplicative ℤ))) {A B : F}
    (h2 : (2:F) ≠ 0) (hv2 : rawExponent V (2:F)=0)
    (hA : A ≠ 0) (hB : B ≠ 0) (hm : A-B ≠ 0) (hp : A+B ≠ 0)
    (ha : rawExponent V A=0) (hb : 0 ≤ rawExponent V B)
    (ht : rawExponent V (A-B)+rawExponent V (A+B)=0) :
    rawExponent V (A-B)=0 ∧ rawExponent V (A+B)=0 := by
  have h := signed_min_exact V h2 hv2 hA hB hm hp
  rw [ha,min_eq_left hb] at h
  have hx := min_le_left (rawExponent V (A-B)) (rawExponent V (A+B))
  have hy := min_le_right (rawExponent V (A-B)) (rawExponent V (A+B))
  omega

def signRemainder (u order : ℕ) (same : Bool) : ℕ :=
  order - if same then 2*u else 0

/-- Once the two signed place exponents have been divided exactly by
e, this is precisely the natural collision budget used by the table. -/
theorem normalized_pair_flip {x y u g : ℕ} (s : Bool)
    (sum : x+y=2*u+g)
    (hx : (if s then 2*u else 0) ≤ x)
    (hy : (if !s then 2*u else 0) ≤ y) :
    signRemainder u x s + signRemainder u y (!s) = g := by
  cases s <;> simp [signRemainder] at hx hy ⊢ <;> omega

/-- A clean row forces each of the six nonnegative remainders to
vanish. At u=0 this forces every pair order to vanish. -/
theorem clean_edges {u : ℕ} (order : Fin 6 → ℕ) (same : Fin 6 → Bool)
    (hbase : ∀ i, (if same i then 2*u else 0) ≤ order i)
    (hclean : (∑ i, signRemainder u (order i) (same i)) = 0) :
    ∀ i, order i = if same i then 2*u else 0 := by
  intro i
  have hz := Finset.single_le_sum (f := fun j => signRemainder u (order j) (same j))
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
  rw [hclean] at hz
  have hb := hbase i
  unfold signRemainder at hz
  omega

#print axioms normalized_pair_flip
#print axioms clean_edges
#print axioms raw_pair_total_actual
#print axioms one_marked_pair_zero
#print axioms signed_min_exact
#print axioms signed_exponents_integral
#print axioms pair_flip_remainders
#print axioms pivot_val_zero_of_dist_one
end StrongRudin.FixedPivot.OddHandoff

