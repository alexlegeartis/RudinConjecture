import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Module.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

/-! A rational, bilinear proof of orthogonality for the three factors.
The place-specific residue formula only enters via Symbol. -/
namespace StrongRudin.Quartet

variable {F A : Type*} [Field F] [AddCommGroup A]

/-- Square-class labels are additive on products of nonzero numbers.
The last two identities are the elementary local symbol identities. -/
structure Symbol (F A : Type*) [Field F] [AddCommGroup A] where
  L : F → A
  div : ∀ a b, a ≠ 0 → b ≠ 0 → L (a/b) = L a - L b
  B : A →+ A →+ ZMod 2
  symm : ∀ a b, B a b = B b a
  neg : ∀ d, d ≠ 0 → B (L d) (L (-d)) = 0
  stein : ∀ t, t ≠ 0 → t ≠ 1 → B (L t) (L (1-t)) = 0

namespace Symbol
variable (S : Symbol F A)

/-- The identity also holds for arbitrary replacement labels at a zero factor. -/
theorem difference {x y d : F} (hd : d ≠ 0) (he : x-y=d)
    {a b : A} (ha : x ≠ 0 → a = S.L x) (hb : y ≠ 0 → b = S.L y) :
    S.B a b = S.B a (S.L (-d)) + S.B (S.L d) b := by
  have z := S.neg d hd
  have aux : S.B (a-S.L d) (b-S.L (-d)) = 0 := by
    by_cases hx : x = 0
    · have hy : y = -d := by rw [← he,hx,zero_sub,neg_neg]
      rw [hb (by rw [hy]; exact neg_ne_zero.mpr hd), hy, sub_self, map_zero]
    by_cases hy : y = 0
    · have hx' : x = d := by rw [← he,hy,sub_zero]
      rw [ha hx, hx', sub_self, map_zero, AddMonoidHom.zero_apply]
    have h : 1-x/d = y/(-d) := by
      rw [div_neg, ← neg_div, ← div_self hd, ← sub_div, ← he, sub_sub_cancel_left]
    have hn : x/d ≠ 1 := by
      intro h1
      have eq := (div_eq_one_iff_eq hd).mp h1
      rw [← he] at eq
      exact hy (by linear_combination eq)
    have st := S.stein (x/d) (div_ne_zero hx hd) hn
    rw [h, S.div x d hx hd, S.div y (-d) hy (neg_ne_zero.mpr hd)] at st
    rwa [ha hx,hb hy]
  simp only [map_sub, AddMonoidHom.sub_apply, z, sub_zero] at aux
  exact sub_eq_zero.mp (by rw [← aux]; abel)

variable [DecidableEq F]

def entry (x y z : F) : A := S.L (if x = 0 then y*z else x)

def valid (x u v : F) : Prop :=
  S.entry x (x+u) (x+v) + S.entry (x+u) x (x+v) + S.entry (x+v) x (x+u) = 0

theorem entry_ne {x y z : F} (hx : x ≠ 0) : S.entry x y z = S.L x := by
  simp [entry,hx]

omit [DecidableEq F] in
private theorem cross {a b c e f g : A}
    (h : a+b+c=0) (k : e+f+g=0)
    (ht : S.B a e + S.B b f + S.B c g = 0) : S.B a f = S.B b e := by
  have hc : c = -(a+b) := by rw [← add_eq_zero_iff_eq_neg]; rwa [add_comm]
  have hg : g = -(e+f) := by rw [← add_eq_zero_iff_eq_neg]; rwa [add_comm]
  rw [hc, hg, map_neg, map_neg, AddMonoidHom.neg_apply, neg_neg] at ht
  simp only [map_add, AddMonoidHom.add_apply] at ht
  have two (w : ZMod 2) : w + w = 0 := by
    rw [← two_mul, show (2 : ZMod 2) = 0 by decide, zero_mul]
  have e1 : S.B a f + S.B b e = 0 := by
    calc
      _ = S.B a e + S.B b f + (S.B a e + S.B b e + (S.B a f + S.B b f))
        - (S.B a e + S.B a e) - (S.B b f + S.B b f) := by abel
      _ = 0 := by rw [two, two,sub_zero,sub_zero]; exact ht
  exact (add_right_cancel (e1.trans (two (S.B b e)).symm))

theorem orthogonal {x y u v : F} (hx : S.valid x u v) (hy : S.valid y u v) :
    S.B (S.entry x (x+u) (x+v)) (S.entry (y+u) y (y+v)) =
    S.B (S.entry (x+u) x (x+v)) (S.entry y (y+u) (y+v)) := by
  by_cases he : x = y
  · subst y; exact S.symm _ _
  have hd := sub_ne_zero.mpr he
  apply S.cross hx hy
  rw [S.difference hd (show x-y=x-y from rfl) (S.entry_ne) (S.entry_ne),
      S.difference hd (show (x+u)-(y+u)=x-y by abel) (S.entry_ne) (S.entry_ne),
      S.difference hd (show (x+v)-(y+v)=x-y by abel) (S.entry_ne) (S.entry_ne)]
  unfold valid at hx hy
  have h1 := congrArg (fun a => S.B a (S.L (-(x-y)))) hx
  have h2 := congrArg (fun b => S.B (S.L (x-y)) b) hy
  simp only [map_add, AddMonoidHom.add_apply, map_zero, AddMonoidHom.zero_apply] at h1 h2
  have swap (a b c d e f : ZMod 2) : a+b+(c+d)+(e+f)=a+c+e+(b+d+f) := by abel
  rw [swap, h1, h2, add_zero]

end Symbol

namespace Residues

/-- The odd-prime table, with f the nonsquare bit of -1. -/
def oddPair (f a t b w : ℕ) := (a*b*f + a*w + b*t) % 2

theorem odd_table : ∀ f a t : Fin 2,
    oddPair f a t a ((f.val+t.val)%2) = 0 ∧
    oddPair f a t 0 0 = 0 ∧
    (oddPair f a t 1 0 = 0 → oddPair f a t 0 1 = 0 → a.val = 0 ∧ t.val = 0) := by
  decide +kernel

/-- The two unit bits used by the program are the middle and high bits
of an odd residue. Their xor is the second unit character. -/
theorem unit_bits : ∀ i j : Fin 4,
    let z := 2*i.val+1
    let w := 2*j.val+1
    (z*z/8)%2 = (z/2+z/4)%2 ∧ ((z*w)%8) / 2 = (i.val ^^^ j.val) := by
  decide +kernel

/-- At two use odd representatives 1,3,5,7. Integer division supplies
the two unit bits (z-1)/2 and (z²-1)/8 after reduction modulo two. -/
def dyad (a z b w : ℕ) := ((z/2)*(w/2) + a*(w*w/8) + b*(z*z/8)) % 2

theorem dyad_table : ∀ (a : Fin 2) (i : Fin 4),
    let z := 2*i.val+1
    dyad a z a (8-z) = 0 ∧
    dyad 1 z 0 ((17-2*z)%8) = 0 ∧
    dyad 2 z 0 ((33-4*z)%8) = 0 ∧
    dyad a z 0 1 = 0 ∧
    (dyad a z 1 1 = 0 → dyad a z 0 3 = 0 → dyad a z 0 5 = 0 →
      a.val = 0 ∧ i.val = 0) := by
  decide +kernel

end Residues
end StrongRudin.Quartet
