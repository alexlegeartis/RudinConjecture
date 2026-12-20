import Mathlib.Data.Int.GCD
import Mathlib.Algebra.GCDMonoid.Basic
import Mathlib.Algebra.GCDMonoid.Nat
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The common evaluation at -u, including primitive factorization over ℤ
and the cancellation bound. No choice of elliptic-curve library is needed. -/
namespace StrongRudin.Quartet
namespace Addition

variable {A : Type*} [CommRing A]

def cubic (u v x : A) := x*(x+u)*(x+v)

def poly (u v X Z Y W t : A) :=
  (X*Y+u*v*Z*W-t*(X*W+Y*Z))^2 - 4*X*Y*Z*W*(t+u)*(t+v)

/-- The two chord numerators give the factorization of R, even with
either sign of y. The ordinate hypotheses are the curve equations. -/
theorem chords (u v x z y w t : A) (hy : y^2 = cubic u v x) (hw : w^2 = cubic u v z) :
    let D := (x-z)^2
    let B := (t+x+z+u+v)*D
    (B-(y-w)^2)*(B-(y+w)^2) = D*poly u v x 1 z 1 t := by
  dsimp only
  rw [show ∀ a : A, (a-(y-w)^2)*(a-(y+w)^2) =
    (a-y^2-w^2)^2-4*y^2*w^2 by intro a; ring, hy, hw]
  unfold cubic poly
  ring

theorem evaluate (u v X Z Y W : A) :
    poly u v X Z Y W (-u) = (X*Y+u*(X*W+Y*Z)+u*v*Z*W)^2 := by
  unfold poly
  ring

theorem diagonal (u v X Z t : A) :
    poly u v X Z X Z t = (X^2-u*v*Z^2)^2 - 4*X*Z*(X+u*Z)*(X+v*Z)*t := by
  unfold poly
  ring

theorem tangent (u v x : A) :
    (3*x^2+2*(u+v)*x+u*v)^2-4*cubic u v x*(2*x+u+v) = (x^2-u*v)^2 := by
  unfold cubic
  ring

private theorem dvd_pair {a b x m : ℤ} (co : IsCoprime a b)
    (ha : m ∣ x*a) (hb : m ∣ x*b) : m ∣ x := by
  obtain ⟨r,s,h⟩ := co
  have he : x*a*r+x*b*s=x := by
    rw [show x*a*r+x*b*s=x*(r*a+s*b) by ring, h, mul_one]
  exact he ▸ dvd_add (dvd_mul_of_dvd_left ha r) (dvd_mul_of_dvd_left hb s)

/-- A quadratic with two primitive projective roots. The choice (1,0)
for infinity also covers the linear polynomial on the diagonal. -/
theorem primitive_product {a b c d A B C : ℤ}
    (ha : a ≠ 0) (hc : c ≠ 0) (ab : IsCoprime a b) (cd : IsCoprime c d)
    (lead : C*(b*d) = A*(a*c)) (mid : C*(a*d+b*c) = B*(a*c)) (u : ℤ) :
    (a+u*b)*(c+u*d) ∣ C+u*B+u^2*A := by
  have p : a*c ∣ C*(b*d) := lead ▸ dvd_mul_left _ _
  have q : a*c ∣ C*(a*d+b*c) := mid ▸ dvd_mul_left _ _
  have h : a ∣ C := by
    have hd : a ∣ C*d := by
      apply ab.dvd_of_dvd_mul_right
      rw [mul_right_comm,mul_assoc]
      exact (dvd_mul_right a c).trans p
    have he := (dvd_mul_right a c).trans q
    rw [mul_add] at he
    have hf := (dvd_add_right (dvd_mul_of_dvd_right (dvd_mul_right a d) C)) |>.mp he
    rw [mul_left_comm] at hf
    exact dvd_pair cd (ab.dvd_of_dvd_mul_left hf) hd
  obtain ⟨k,rfl⟩ := h
  rw [mul_assoc] at p q
  have hp := (mul_dvd_mul_iff_left ha).mp p
  have hq := (mul_dvd_mul_iff_left ha).mp q
  rw [mul_add] at hq
  have he := (dvd_add_left (dvd_mul_of_dvd_right (dvd_mul_left c b) k)).mp hq
  rw [← mul_assoc] at hp he
  have hk := dvd_pair ab (cd.dvd_of_dvd_mul_right he) (cd.dvd_of_dvd_mul_right hp)
  obtain ⟨l,rfl⟩ := hk
  have hz := mul_ne_zero ha hc
  have e : A = l*(b*d) := mul_left_cancel₀ hz (by rw [mul_comm _ A, ← lead]; ring)
  have g : B = l*(a*d+b*c) := mul_left_cancel₀ hz (by rw [mul_comm _ B, ← mid]; ring)
  exact ⟨l,by rw [e,g]; ring⟩

private theorem coprime_fourth {a b : ℤ} (h : IsCoprime a b) : IsCoprime a (b^4) := by
  rw [show b^4=b*b*(b*b) by ring]
  exact (h.mul_right h).mul_right (h.mul_right h)

/-- The common factor in the duplication formula is uniformly bounded.
This is the integer cancellation step in the lower height bound. -/
theorem cancellation (u v X Z : ℤ) (h : IsCoprime X Z) :
    gcd ((X^2-u*v*Z^2)^2) (4*X*Z*(X+u*Z)*(X+v*Z)) ∣ 4*(u*v*(v-u))^4 := by
  let F := (X^2-u*v*Z^2)^2
  have shift (k : ℤ) : gcd F (X+k*Z) ∣ (k^2-u*v)^2 := by
    have e := (h.add_mul_right_left k).of_isCoprime_of_dvd_left (gcd_dvd_right F (X+k*Z))
    apply (coprime_fourth e).dvd_of_dvd_mul_right
    apply (dvd_sub_right (gcd_dvd_left F (X+k*Z))).mp
    rw [show F - (k^2-u*v)^2*Z^4 =
      (X+k*Z)*((X-k*Z)*(X^2+k^2*Z^2-2*u*v*Z^2)) by dsimp [F]; ring]
    exact dvd_mul_of_dvd_left (gcd_dvd_right _ _) _
  have dz : gcd F Z ∣ 1 := by
    have e := h.symm.of_isCoprime_of_dvd_left (gcd_dvd_right F Z)
    apply (coprime_fourth e).dvd_of_dvd_mul_right
    apply (dvd_sub_right (gcd_dvd_left F Z)).mp
    rw [show F - 1*X^4 = Z*(u*v*Z*(u*v*Z^2-2*X^2)) by dsimp [F]; ring]
    exact dvd_mul_of_dvd_left (gcd_dvd_right _ _) _
  have dx := shift 0
  rw [zero_mul, add_zero] at dx
  rw [show 4*(u*v*(v-u))^4 =
    4*(0^2-u*v)^2*1*(u^2-u*v)^2*(v^2-u*v)^2 by ring]
  refine (gcd_mul_dvd_mul_gcd F _ _).trans (mul_dvd_mul ?_ (shift v))
  refine (gcd_mul_dvd_mul_gcd F _ _).trans (mul_dvd_mul ?_ (shift u))
  refine (gcd_mul_dvd_mul_gcd F _ _).trans (mul_dvd_mul ?_ dz)
  exact (gcd_mul_dvd_mul_gcd F _ _).trans (mul_dvd_mul (gcd_dvd_right F 4) dx)

private theorem inside {x z u : ℤ} (hx : 0 < x) (hz : 0 ≤ z) (hu : 1 ≤ u) :
    max x z ≤ x+u*z := by
  have := mul_le_mul_of_nonneg_right hu hz
  omega

/-- Integer height product from the two coefficient relations for
the reduced roots of A t² - B t + C. -/
theorem sum_bound {a b c d A B C u v X Z Y W : ℤ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 < c) (hd : 0 ≤ d)
    (ab : IsCoprime a b) (cd : IsCoprime c d)
    (lead : C*(b*d) = A*(a*c)) (mid : C*(a*d+b*c) = B*(a*c))
    (hu : 1 ≤ u) (huv : u < v) (hx : 0 < X) (hz : 0 ≤ Z) (hy : 0 < Y) (hw : 0 ≤ W)
    (ev : C+u*B+u^2*A = poly u v X Z Y W (-u)) :
    max a b * max c d ≤ (v+1)^4*(max X Z)^2*(max Y W)^2 := by
  have hv : 0 < v := by omega
  have hu' : 0 < u := by omega
  let H := max X Z
  let K := max Y W
  have XH : X ≤ H := le_max_left _ _
  have YK : Y ≤ K := le_max_left _ _
  have ZH : Z ≤ H := le_max_right _ _
  have WK : W ≤ K := le_max_right _ _
  have hh := hx.trans_le XH
  have hk := hy.trans_le YK
  have p := primitive_product ha.ne' hc.ne' ab cd lead mid u
  rw [ev, evaluate] at p
  have sq : 0 < (X*Y+u*(X*W+Y*Z)+u*v*Z*W)^2 := by positivity
  refine le_trans (mul_le_mul (inside ha hb hu) (inside hc hd hu)
    (by omega) (by positivity)) ((Int.le_of_dvd sq p).trans ?_)
  rw [show (v+1)^4*(max X Z)^2*(max Y W)^2 =
    (H*K+v*(H*K+K*H)+v*v*H*K)^2 by change (v+1)^4*H^2*K^2 = _; ring]
  apply pow_le_pow_left₀ (by positivity)
  gcongr

/-- Lower duplication estimate for any positive common factor g
removed from the two duplication coordinates. -/
theorem double_bound {u v X Z Y W g : ℤ} (hu : 1 ≤ u) (huv : u < v)
    (hx : 0 < X) (hz : 0 ≤ Z) (hy : 0 < Y) (cop : IsCoprime X Z)
    (f : (X^2-u*v*Z^2)^2 = g*Y) (s : 4*X*Z*(X+u*Z)*(X+v*Z) = g*W) :
    (max X Z)^4 ≤ 4*(1+u)*(u*v*(v-u))^4*max Y W := by
  have hu' : 0 < u := by omega
  have hv : 0 < v := by omega
  have hp : 0 < v-u := by omega
  have gs := (dvd_gcd (show g ∣ _ from ⟨Y,f⟩) (show g ∣ _ from ⟨W,s⟩)).trans
    (cancellation u v X Z cop)
  have gu := Int.le_of_dvd (by positivity) gs
  have e := (evaluate u v X Z X Z).symm
  rw [diagonal, f, s] at e
  have large : (max X Z)^2 ≤ X*X+u*(X*Z+X*Z)+u*v*Z*Z := by
    have lo : 1 ≤ u*v := by exact mul_pos hu' hv
    have ll := mul_le_mul_of_nonneg_right lo (mul_self_nonneg Z)
    have mid : 0 ≤ u*(X*Z+X*Z) := by positivity
    rcases le_total Z X with h|h
    · rw [max_eq_left h]; linarith only [mid, ll, sq_nonneg Z]
    · rw [max_eq_right h]; linarith only [mid, ll, sq_nonneg X]
  have lo := pow_le_pow_left₀ (sq_nonneg _) large 2
  rw [← pow_mul,e] at lo
  have gp : 0 ≤ g := nonneg_of_mul_nonneg_left (f ▸ sq_nonneg _) hy
  refine lo.trans ?_
  rw [show g*Y-g*W*(-u) = g*(Y+u*W) by ring,
    show 4*(1+u)*(u*v*(v-u))^4*max Y W =
      4*(u*v*(v-u))^4*(max Y W+u*max Y W) by ring]
  have t : 0 < max Y W := hy.trans_le (le_max_left _ _)
  apply mul_le_mul_of_nonneg_left _ gp |>.trans
  · exact mul_le_mul_of_nonneg_right gu (by positivity)
  · exact add_le_add (le_max_left _ _) (mul_le_mul_of_nonneg_left (le_max_right _ _) hu'.le)

end Addition
end StrongRudin.Quartet
