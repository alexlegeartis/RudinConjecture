import StrongRudin.Anchor
import Mathlib.Data.Int.ModEq

/-! The modular sieve in §6. Match a signed slope by cross multiplication.
The same proof works for every positive modulus and any list of tests. -/
namespace StrongRudin.Sieve
open RudinABC

structure Test where
  p : ℕ
  r : ℤ

/-- The residue r represents the signed step D divided by the hit A. -/
def Matches (A D : ℤ) (t : Test) : Prop :=
  0 < t.p ∧ D ≡ A * t.r [ZMOD (t.p : ℤ)]

/-- The bit at r is set as soon as some z < n has square r modulo p. -/
def squares (p : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => squares p n ||| 2^(n^2 % p)

theorem squares_has {n z : ℕ} (p : ℕ) (hz : z < n) :
    (squares p n).testBit (z^2 % p) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [squares, Nat.testBit_or]
    by_cases e : z = n
    · simp [e]
    · simp [ih (by omega)]

def accepts (t : Test) (w : ℤ) : Bool :=
  (squares t.p t.p).testBit ((1+t.r*w) % t.p).toNat

theorem accepts_hit {A D w : ℤ} {t : Test} (ht : Matches A D t)
    (cop : IsCoprime A D) (start : IsSquare A) (hit : IsSquare (A+D*w)) :
    accepts t w = true := by
  obtain ⟨hp,hr⟩ := ht
  obtain ⟨u,v,bez⟩ := cop
  obtain ⟨x,hx⟩ := start
  obtain ⟨y,hy⟩ := hit
  let c := u + v*t.r
  have inv : c*A ≡ 1 [ZMOD (t.p : ℤ)] := by
    rw [show c*A = u*A+v*(A*t.r) by dsimp [c]; ring, ← bez]
    exact (hr.symm.mul_left v).add_left _
  have hy' : y*y ≡ A*(1+t.r*w) [ZMOD (t.p : ℤ)] := by
    rw [← hy,show A*(1+t.r*w) = A+(A*t.r)*w by ring]
    exact (hr.mul_right w).add_left _
  let z := c*x*y
  have hz : z^2 ≡ 1+t.r*w [ZMOD (t.p : ℤ)] := by
    calc
      z^2 = c^2*A*(y*y) := by dsimp [z]; rw [hx]; ring
      _ ≡ c^2*A*(A*(1+t.r*w)) [ZMOD (t.p : ℤ)] := hy'.mul_left _
      _ = (c*A)^2*(1+t.r*w) := by ring
      _ ≡ 1+t.r*w [ZMOD (t.p : ℤ)] := by simpa using (inv.pow 2).mul_right (1+t.r*w)
  have pos : (0:ℤ) < t.p := by exact_mod_cast hp
  have a := Int.emod_nonneg z pos.ne'
  have b := Int.emod_lt_of_pos z pos
  have eq : (z % t.p).toNat^2 % t.p = ((1+t.r*w) % t.p).toNat := by
    have e : (z % t.p)^2 % t.p = (1+t.r*w) % t.p :=
      ((Int.mod_modEq z t.p).pow 2).trans hz
    have h : (((z % t.p).toNat^2 % t.p : ℕ) : ℤ) = (1+t.r*w) % t.p := by
      rw [Int.natCast_emod, Int.natCast_pow, Int.toNat_of_nonneg a, e]
    rw [← h, Int.toNat_natCast]
  unfold accepts
  rw [← eq]
  exact squares_has _ (by omega)

/-- Index i stands for the signed offset i − L. -/
def survivors (L : ℕ) (tests : List Test) : Finset ℕ :=
  (Finset.range (2*L+1)).filter fun i : ℕ => tests.all (fun t => accepts t (i-L : ℤ))

/-- More than last offsets must remain after any compatible set of tests. -/
def Pass (last L : ℕ) (A D : ℤ) : Prop :=
  ∀ tests : List Test, (∀ t ∈ tests, Matches A D t) → last < (survivors L tests).card

theorem pass {last L j : ℕ} {q a : ℤ} (cop : IsCoprime a q)
    (count : last < QZ (L+1) q a) (hj : j ≤ L) (start : IsSquare (a+q*j))
    (e : ℤ) (sign : e = 1 ∨ e = -1) : Pass last L (a+q*j) (e*q) := by
  intro tests matchAll
  let f (i : ℕ) := e*((i : ℤ)-j)
  have base := cop.add_mul_left_left (j : ℤ)
  have unit : IsCoprime (a+q*j) (e*q) := by
    rcases sign with rfl|rfl
    · simpa using base
    · simpa using base.neg_right
  let index (i : ℕ) := (f i+L).toNat
  have bound (i : ℕ) (hi : i ∈ squareIndices (L+1) q a) :
      -(L:ℤ) ≤ f i ∧ f i ≤ L := by
    have := ((mem_squareIndices ..).mp hi).1
    rcases sign with rfl|rfl <;> simp [f] <;> omega
  have into : Set.MapsTo index (squareIndices (L+1) q a) (survivors L tests) := by
    intro i hi
    have := bound i hi
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by dsimp [index]; omega), ?_⟩
    apply List.all_eq_true.mpr
    intro t ht
    rw [show (index i:ℤ)-L = f i by dsimp [index]; omega]
    apply accepts_hit (matchAll t ht) unit start
    rw [show a+q*j+e*q*f i = q*i+a by rcases sign with rfl|rfl <;> dsimp [f] <;> ring]
    exact ((mem_squareIndices ..).mp hi).2
  have inj : Set.InjOn index (squareIndices (L+1) q a) := by
    intro i hi k hk eq
    have bi := bound i hi
    have bk := bound k hk
    have e' : f i = f k := by dsimp [index] at eq; omega
    rcases sign with rfl|rfl <;> simp [f] at e' <;> omega
  exact count.trans_le (Finset.card_le_card_of_injOn index into inj)

end StrongRudin.Sieve
