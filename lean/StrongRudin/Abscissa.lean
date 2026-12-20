import StrongRudin.QuartetHeight
import StrongRudin.Sieve
import Mathlib.Data.ZMod.Basic

/-! The abscissae of successive multiples from the polynomial R of §6.
In the odd step the two arguments have difference T. Keep unreduced
coordinates so that both steps commute with reduction modulo p. -/
namespace StrongRudin.Quartet.Abscissa
open Addition RudinABC

variable {R S : Type*} [CommRing R] [CommRing S]

def dbl (u v : R) (a : R × R) : R × R :=
  ((a.1^2-u*v*a.2^2)^2, 4*a.1*a.2*(a.1+u*a.2)*(a.1+v*a.2))

def adjacent (b u v : R) (a c : R × R) : R × R :=
  ((a.1*c.1-u*v*a.2*c.2)^2, b*(a.1*c.2-c.1*a.2)^2)

/-- b is the abscissa of T, i.e. the product bc in the paper. Only n ≥ 1 is used. -/
def value (b u v : R) (n : ℕ) : R × R :=
  if n ≤ 1 then (b,1)
  else if n % 2 = 0 then dbl u v (value b u v (n/2))
  else adjacent b u v (value b u v (n/2)) (value b u v (n/2+1))
termination_by n
decreasing_by all_goals omega

theorem map_value (g : R →+* S) (b u v : R) (n : ℕ) :
    Prod.map g g (value b u v n) = value (g b) (g u) (g v) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [value.eq_def b u v n, value.eq_def (g b) (g u) (g v) n]
    split
    · simp
    · split
      · rw [← ih (n/2) (by omega)]
        simp [dbl, map_ofNat]
      · rw [← ih (n/2) (by omega), ← ih (n/2+1) (by omega)]
        simp [adjacent]

/-- Only the two factorizations of R on the actual multiples are needed.
In the odd step the known root b is x(T). -/
structure Law (b u v : ℚ) (x : ℕ → ℚ) : Prop where
  first : x 1 = b
  even : ∀ i, 0 < i → poly u v (x i) 1 (x i) 1 (x (2*i)) = 0
  odd : ∀ i, 0 < i → ∀ t, poly u v (x i) 1 (x (i+1)) 1 t =
    (x i - x (i+1))^2 * (t-b) * (t-x (2*i+1))

theorem represents {b u v : ℚ} {x : ℕ → ℚ} (h : Law b u v x)
    (n : ℕ) (hn : 0 < n) : (value b u v n).1 = x n * (value b u v n).2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [value]
    split
    · rw [show n = 1 by omega, h.first]; simp
    · have step := ih (n/2) (by omega) (by omega)
      split
      · have e := h.even (n/2) (by omega)
        rw [diagonal, show 2*(n/2) = n by omega] at e
        simp only [dbl,step]
        linear_combination ((value b u v (n/2)).2)^4 * e
      · have e := h.odd (n/2) (by omega) 0
        rw [show 2*(n/2)+1 = n by omega] at e
        unfold poly at e
        simp only [adjacent,step,ih (n/2+1) (by omega) (by omega)]
        linear_combination ((value b u v (n/2)).2 * (value b u v (n/2+1)).2)^2 * e

/-- The signed slope equation in integers. No normalization of X/Z is required. -/
theorem ratio {A D b u v C : ℤ} {x : ℕ → ℚ} (h : Law b u v x)
    {m : ℕ} (hm : 0 < m) (rel : (A:ℚ)*(x m-b) = C*(D:ℚ)) :
    A*((value b u v m).1 - b*(value b u v m).2) = (C*(value b u v m).2)*D := by
  have hx := represents h m hm
  have e := map_value (Int.castRingHom ℚ) b u v m
  simp only [Int.coe_castRingHom] at e
  rw [← e] at hx
  simp only [Prod.map_fst,Prod.map_snd] at hx
  apply Int.cast_injective (α := ℚ)
  push_cast
  rw [hx]
  linear_combination ((value b u v m).2:ℚ) * rel

/-- Compute only residues. No primality test or division by a nonunit. -/
def valid (b u v C : ℤ) (m : ℕ) (t : Sieve.Test) : Bool :=
  let a := value (b : ZMod t.p) (u : ZMod t.p) (v : ZMod t.p) m
  let den := C*a.2
  decide (0 < t.p ∧ den*den⁻¹ = 1 ∧ a.1-b*a.2 = den*t.r)

theorem valid_matches {b u v C A D : ℤ} {m : ℕ} {t : Sieve.Test}
    (eq : A*((value b u v m).1-b*(value b u v m).2) = (C*(value b u v m).2)*D)
    (test : valid b u v C m t = true) : Sieve.Matches A D t := by
  have ev := map_value (Int.castRingHom (ZMod t.p)) b u v m
  simp only [Int.coe_castRingHom] at ev
  simp only [valid,decide_eq_true_eq,← ev, Prod.map_fst, Prod.map_snd] at test
  obtain ⟨hp,unit,residue⟩ := test
  refine ⟨hp,(ZMod.intCast_eq_intCast_iff ..).mp ?_⟩
  have e := congrArg (fun a : ℤ => (a : ZMod t.p)) eq
  push_cast at e ⊢
  rw [residue] at e
  let V := (C:ZMod t.p)*(value b u v m).2
  calc
    (D : ZMod t.p) = V⁻¹*(V*D) := by rw [← mul_assoc,mul_comm V⁻¹ V,show V*V⁻¹=1 from unit,one_mul]
    _ = A*t.r := by
      rw [show V*D = A*(V*t.r) from e.symm, show V⁻¹*(A*(V*t.r)) = (V*V⁻¹)*(A*t.r) by ring,
        show V*V⁻¹=1 from unit,one_mul]

/-- A list of residue masks with too few survivors excludes the proposed
multiple. The recurrence and all mask intersections are justified here. -/
theorem exclude {b u v C q a e : ℤ} {x : ℕ → ℚ} {m L last j : ℕ}
    (law : Law b u v x) (hm : 0 < m)
    (hj : j ≤ L) (cop : IsCoprime a q) (hit : IsSquare (a+q*j))
    (sign : e = 1 ∨ e = -1)
    (rel : ((a+q*j:ℤ):ℚ)*(x m-b) = C*((e*q:ℤ):ℚ))
    (tests : List Sieve.Test) (ok : tests.all (valid b u v C m) = true)
    (few : (Sieve.survivors L tests).card ≤ last) : QZ (L+1) q a ≤ last := by
  by_contra! many
  have pass := Sieve.pass cop many hj hit e sign
  refine few.not_gt (pass tests ?_)
  intro t ht
  have test := List.all_eq_true.mp ok t ht
  exact valid_matches (ratio law hm rel) test

/-- A concrete sieve step for (0,1,2,11), dilation one and m=5.
The curve law and the proposed slope are the only curve inputs.
The kernel computes the residues and the intersection from scratch. -/
theorem exclude_fifth {q a : ℤ} {j : ℕ} (hj : j ≤ 96) (cop : IsCoprime a q)
    (hit : IsSquare (a+q*j)) {e : ℤ} (sign : e = 1 ∨ e = -1)
    {x : ℕ → ℚ} (h : Law 2 9 20 x)
    (rel : ((a+q*j:ℤ):ℚ)*(x 5-2) = 22*((e*q:ℤ):ℚ)) : QZ 97 q a ≤ 8 := by
  apply exclude (b := 2) (u := 9) (v := 20) (C := 22) (m := 5) (L := 96)
    h (by decide) hj cop hit sign rel [⟨193,189⟩,⟨197,32⟩,⟨199,113⟩,⟨211,193⟩]
  · decide +kernel
  · decide +kernel

end StrongRudin.Quartet.Abscissa
