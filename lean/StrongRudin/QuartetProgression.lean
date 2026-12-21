import StrongRudin.Abscissa
import StrongRudin.Anchor

/-! The actual affine coordinates in §6 of the strong Rudin proof. The
orientation changes the signed slope and not the three squareclasses. -/
namespace StrongRudin.Quartet.Progression

open Addition

def shapeU (b c d : ℚ) : ℚ := b * (d-c)
def shapeV (b c d : ℚ) : ℚ := c * (d-b)
def anchorX (b c : ℚ) : ℚ := b*c
def anchorY (b c d : ℚ) : ℚ := b*c*d
def hitX (b c d t : ℚ) : ℚ := anchorX b c + anchorY b c d*t
def hitY (b c d rb rc rd : ℚ) : ℚ := anchorY b c d*rb*rc*rd

theorem shape_order {b c d : ℚ} (hb : 0 < b) (hbc : b < c) (hcd : c < d) :
    0 < shapeU b c d ∧ shapeU b c d < shapeV b c d := by
  have hd := (hb.trans hbc).trans hcd
  constructor
  · exact mul_pos hb (sub_pos.mpr hcd)
  · apply sub_pos.mp
    rw [show shapeV b c d - shapeU b c d = d*(c-b) by unfold shapeV shapeU; ring]
    exact mul_pos hd (sub_pos.mpr hbc)

theorem factor_x (b c d t : ℚ) : hitX b c d t = (b*c)*(1+d*t) := by
  unfold hitX anchorX anchorY
  ring

theorem factor_u (b c d t : ℚ) :
    hitX b c d t + shapeU b c d = (b*d)*(1+c*t) := by
  unfold hitX anchorX anchorY shapeU
  ring

theorem factor_v (b c d t : ℚ) :
    hitX b c d t + shapeV b c d = (c*d)*(1+b*t) := by
  unfold hitX anchorX anchorY shapeV
  ring

/-- The point T=(bc,bcd), not a point chosen abstractly from its class. -/
theorem anchor_eq (b c d : ℚ) :
    (anchorY b c d)^2 = cubic (shapeU b c d) (shapeV b c d) (anchorX b c) := by
  unfold anchorY cubic shapeU shapeV anchorX
  ring

/-- Exact progression-to-affine bridge, with all three explicitly witnessed
ratio squares. These are the three equalities used for the Kummer class. -/
structure Coordinates (b c d t : ℚ) : Type where
  rb : ℚ
  rc : ℚ
  rd : ℚ
  rb_ne : rb ≠ 0
  rc_ne : rc ≠ 0
  rd_ne : rd ≠ 0
  rb_sq : rb^2 = 1+b*t
  rc_sq : rc^2 = 1+c*t
  rd_sq : rd^2 = 1+d*t

namespace Coordinates

variable {b c d t : ℚ}

def x (_ : Coordinates b c d t) : ℚ := hitX b c d t
def y (P : Coordinates b c d t) : ℚ := hitY b c d P.rb P.rc P.rd

theorem factors (P : Coordinates b c d t) :
    P.x = (b*c)*P.rd^2 ∧
    P.x+shapeU b c d = (b*d)*P.rc^2 ∧
    P.x+shapeV b c d = (c*d)*P.rb^2 := by
  dsimp [x]
  exact ⟨by rw [P.rd_sq, factor_x], by rw [P.rc_sq, factor_u],
    by rw [P.rb_sq, factor_v]⟩

theorem y_sq (P : Coordinates b c d t) :
    P.y^2 = cubic (shapeU b c d) (shapeV b c d) P.x := by
  obtain ⟨hd,hc,hb⟩ := P.factors
  unfold cubic
  rw [hc,hb,hd]
  unfold y hitY anchorY
  ring

theorem x_pos (P : Coordinates b c d t) (hb : 0 < b) (hbc : b < c) : 0 < P.x := by
  rw [P.factors.1]
  exact mul_pos (mul_pos hb (hb.trans hbc)) (sq_pos_of_ne_zero P.rd_ne)

theorem y_ne (P : Coordinates b c d t) (hb : 0 < b) (hbc : b < c) (hcd : c < d) :
    P.y ≠ 0 := by
  have hc := hb.trans hbc
  have hd := hc.trans hcd
  unfold y hitY anchorY
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero hb.ne' hc.ne') hd.ne') P.rb_ne) P.rc_ne) P.rd_ne

theorem x_ne_anchor (P : Coordinates b c d t) (hb : 0 < b) (hbc : b < c)
    (hcd : c < d) (ht : t ≠ 0) : P.x ≠ anchorX b c := by
  have hc := hb.trans hbc
  have hd := hc.trans hcd
  show anchorX b c + anchorY b c d*t ≠ anchorX b c
  intro e
  have eq : anchorY b c d * t = 0 := by linarith only [e]
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero hb.ne' hc.ne') hd.ne') ht) eq

end Coordinates

/-- The actual nonzero integer square roots, divided by the anchor root,
produce the exact three ratios. The signed step S may be negative. -/
def coordinatesOfRoots {b c d A S r0 rb rc rd : ℤ}
    (h0 : r0 ≠ 0) (hb : rb ≠ 0) (hc : rc ≠ 0) (hd : rd ≠ 0)
    (h0sq : r0^2 = A) (hbsq : rb^2 = A+S*b)
    (hcsq : rc^2 = A+S*c) (hdsq : rd^2 = A+S*d) :
    Coordinates b c d ((S:ℚ)/A) := by
  have A0 : (A:ℚ) ≠ 0 := by
    have hh : (r0:ℚ)^2 = A := by exact_mod_cast h0sq
    rw [← hh]
    exact pow_ne_zero _ (by exact_mod_cast h0)
  have eqn (i r : ℤ) (hr : r^2 = A+S*i) :
      ((r:ℚ)/r0)^2 = 1+(i:ℚ)*((S:ℚ)/A) := by
    have E : (r:ℚ)^2 = (A:ℚ)+(S:ℚ)*(i:ℚ) := by exact_mod_cast hr
    have F : (r0:ℚ)^2 = (A:ℚ) := by exact_mod_cast h0sq
    rw [div_pow, E, F]
    field_simp [A0]
  exact ⟨(rb:ℚ)/r0, (rc:ℚ)/r0, (rd:ℚ)/r0,
    div_ne_zero (by exact_mod_cast hb) (by exact_mod_cast h0),
    div_ne_zero (by exact_mod_cast hc) (by exact_mod_cast h0),
    div_ne_zero (by exact_mod_cast hd) (by exact_mod_cast h0),
    eqn b rb hbsq, eqn c rc hcsq, eqn d rd hdsq⟩

private theorem nonzeroRoot {a : ℤ} (ha : a ≠ 0) (hs : IsSquare a) :
    ∃ r : ℤ, r ≠ 0 ∧ r^2 = a := by
  obtain ⟨r,hr⟩ := hs
  refine ⟨r, ?_, ?_⟩
  · intro e
    exact ha (by simp [hr,e])
  · simpa only [pow_two] using hr.symm

/-- Whole actual-input bridge once an arbitrary signed dilation has been
specified. No primality, coprimality, or height hypothesis is used here. -/
theorem from_hits {b c d A S : ℤ}
    (h0 : A ≠ 0) (hb : A+S*b ≠ 0) (hc : A+S*c ≠ 0) (hd : A+S*d ≠ 0)
    (s0 : IsSquare A) (sb : IsSquare (A+S*b))
    (sc : IsSquare (A+S*c)) (sd : IsSquare (A+S*d)) :
    Nonempty (Coordinates b c d ((S:ℚ)/A)) := by
  obtain ⟨r0,n0,e0⟩ := nonzeroRoot h0 s0
  obtain ⟨rb,nb,eb⟩ := nonzeroRoot hb sb
  obtain ⟨rc,nc,ec⟩ := nonzeroRoot hc sc
  obtain ⟨rd,nd,ed⟩ := nonzeroRoot hd sd
  exact ⟨coordinatesOfRoots n0 nb nc nd e0 eb ec ed⟩

/-- This is the exact signed relation in the integer abscissa sieve:
C=ρbcd and D=ηq. There is no absolute value at this stage. -/
theorem signed_slope {b c d A q η ρ : ℤ} (hA : A ≠ 0) :
    (A:ℚ) * (hitX b c d (((η*ρ*q:ℤ):ℚ)/A) - ((b*c:ℤ):ℚ)) =
      ((ρ*b*c*d:ℤ):ℚ) * ((η*q:ℤ):ℚ) := by
  have A0 : (A:ℚ) ≠ 0 := by exact_mod_cast hA
  unfold hitX anchorX anchorY
  push_cast
  field_simp [A0]
  ring

/-- If the certified multiple is the point of the quartet, use its actual
signed relation directly in the existing integer abscissa recurrence. -/
theorem signed_sieve_relation {b c d A q η ρ : ℤ} {a : ℕ → ℚ}
    (hA : A ≠ 0)
    (law : Abscissa.Law ((b*c:ℤ):ℚ) ((b*(d-c):ℤ):ℚ) ((c*(d-b):ℤ):ℚ) a)
    {m : ℕ} (hm : 0 < m)
    (hx : a m = hitX b c d (((η*ρ*q:ℤ):ℚ)/A)) :
    let w := Abscissa.value (b*c) (b*(d-c)) (c*(d-b)) m
    A*(w.1 - (b*c)*w.2) = ((ρ*b*c*d)*w.2)*(η*q) := by
  dsimp only
  apply Abscissa.ratio law hm
  rw [hx]
  simpa only [mul_comm] using (signed_slope (b:=b) (c:=c) (d:=d) (A:=A)
    (q:=q) (η:=η) (ρ:=ρ) hA)

/-- The signed normalized slope agrees with the paper's α=(x-bc)/(ρbcd).
This also proves that its denominator and numerator make sense. -/
theorem normalized_slope {b c d A q η ρ : ℤ}
    (hA : A ≠ 0) (hρ : ρ ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0) :
    (hitX b c d (((η*ρ*q:ℤ):ℚ)/A) - ((b*c:ℤ):ℚ)) / ((ρ*b*c*d:ℤ):ℚ)
      = ((η*q:ℤ):ℚ)/A := by
  have A0 : (A:ℚ) ≠ 0 := by exact_mod_cast hA
  have C0 : ((ρ*b*c*d:ℤ):ℚ) ≠ 0 := by
    exact_mod_cast mul_ne_zero (mul_ne_zero (mul_ne_zero hρ hb) hc) hd
  apply (div_eq_div_iff C0 A0).mpr
  rw [mul_comm _ (A:ℚ)]
  exact (signed_slope (b:=b) (c:=c) (d:=d) (A:=A) (q:=q) (η:=η) (ρ:=ρ) hA).trans (mul_comm _ _)

/-- Genuine progression indices, including a reflected shape. The anchor
may be either end of the quartet; positivity is checked on the actual
indices and never on a reflected negative step. -/
theorem from_indices {N j0 jb jc jd : ℕ} {a q b c d η ρ : ℤ}
    (ha : 0 < a) (hq : 0 < q)
    (hjb : (jb:ℤ) = j0+η*ρ*b) (hjc : (jc:ℤ) = j0+η*ρ*c)
    (hjd : (jd:ℤ) = j0+η*ρ*d)
    (s0 : j0 ∈ RudinABC.squareIndices N q a)
    (sb : jb ∈ RudinABC.squareIndices N q a)
    (sc : jc ∈ RudinABC.squareIndices N q a)
    (sd : jd ∈ RudinABC.squareIndices N q a) :
    Nonempty (Coordinates b c d (((η*ρ*q:ℤ):ℚ)/(a+q*j0:ℤ))) := by
  let A : ℤ := a+q*j0
  have H (i : ℕ) : 0 < q*(i:ℤ)+a := by
    exact add_pos_of_nonneg_of_pos (mul_nonneg hq.le (by positivity)) ha
  have E (j : ℕ) (i : ℤ) (hj : (j:ℤ) = j0+η*ρ*i) :
      A+(η*ρ*q)*i = q*j+a := by
    dsimp [A]
    rw [hj]
    ring
  have es0 : a+q*(j0:ℤ) = q*j0+a := add_comm _ _
  have esb := E jb b hjb
  have esc := E jc c hjc
  have esd := E jd d hjd
  apply from_hits
  · rw [es0]; exact (H j0).ne'
  · rw [esb]; exact (H jb).ne'
  · rw [esc]; exact (H jc).ne'
  · rw [esd]; exact (H jd).ne'
  · rw [es0]; exact ((RudinABC.mem_squareIndices ..).mp s0).2
  · rw [esb]; exact ((RudinABC.mem_squareIndices ..).mp sb).2
  · rw [esc]; exact ((RudinABC.mem_squareIndices ..).mp sc).2
  · rw [esd]; exact ((RudinABC.mem_squareIndices ..).mp sd).2

/-- Hence an actual ordered quartet furnishes the positive affine
abscissa, nonzero ordinate, and non-anchor condition needed in §6. -/
theorem genuine_point {N j0 jb jc jd : ℕ} {a q b c d η ρ : ℤ}
    (ha : 0 < a) (hq : 0 < q) (hb : 0 < b) (hbc : b < c) (hcd : c < d)
    (hη : η = 1 ∨ η = -1) (hρ : 0 < ρ)
    (hjb : (jb:ℤ) = j0+η*ρ*b) (hjc : (jc:ℤ) = j0+η*ρ*c)
    (hjd : (jd:ℤ) = j0+η*ρ*d)
    (s0 : j0 ∈ RudinABC.squareIndices N q a)
    (sb : jb ∈ RudinABC.squareIndices N q a)
    (sc : jc ∈ RudinABC.squareIndices N q a)
    (sd : jd ∈ RudinABC.squareIndices N q a) :
    let t := (((η*ρ*q:ℤ):ℚ)/(a+q*j0:ℤ))
    ∃ P : Coordinates b c d t,
      0 < P.x ∧ P.y ≠ 0 ∧
      P.y^2 = cubic (shapeU b c d) (shapeV b c d) P.x ∧ P.x ≠ anchorX b c := by
  dsimp only
  obtain ⟨P⟩ := from_indices ha hq hjb hjc hjd s0 sb sc sd
  have hb' : 0 < (b:ℚ) := by exact_mod_cast hb
  have hbc' : (b:ℚ) < c := by exact_mod_cast hbc
  have hcd' : (c:ℚ) < d := by exact_mod_cast hcd
  have hη0 : η ≠ 0 := hη.elim (fun e => by simp [e]) (fun e => by simp [e])
  have hn : η*ρ*q ≠ 0 := mul_ne_zero (mul_ne_zero hη0 hρ.ne') hq.ne'
  have hd : 0 < a+q*(j0:ℤ) :=
    add_pos_of_pos_of_nonneg ha (mul_nonneg hq.le (by positivity))
  have ht : (((η*ρ*q:ℤ):ℚ)/(a+q*j0:ℤ)) ≠ 0 :=
    div_ne_zero (by exact_mod_cast hn) (by exact_mod_cast hd.ne')
  exact ⟨P, P.x_pos hb' hbc', P.y_ne hb' hbc' hcd', P.y_sq,
    P.x_ne_anchor hb' hbc' hcd' ht⟩

/-- Taking the absolute value only at the final exact-reconstruction step
gives the same original positive step and anchor term. -/
theorem recover_unsigned {A q η n den : ℤ} (hA : 0 < A) (hq : 0 < q)
    (hη : η = 1 ∨ η = -1) (hn : 0 < n)
    (hAq : IsCoprime A q) (hden : IsCoprime den n)
    (hrel : ((n:ℚ)/den) = |((η*q:ℤ):ℚ)/A|) (hden0 : den ≠ 0) :
    n=q ∧ den=A := by
  have A' : (A:ℚ) ≠ 0 := by exact_mod_cast hA.ne'
  have den' : (den:ℚ) ≠ 0 := by exact_mod_cast hden0
  have Apos : 0 < (A:ℚ) := by exact_mod_cast hA
  have qpos : 0 < (q:ℚ) := by exact_mod_cast hq
  have absEq : |((η*q:ℤ):ℚ)/A| = (q:ℚ)/A := by
    rcases hη with e | e
    · simp [e, abs_of_pos (div_pos qpos Apos)]
    · simp [e, neg_div, abs_of_pos (div_pos qpos Apos)]
  rw [absEq] at hrel
  have e := (div_eq_div_iff den' A').mp hrel
  exact Anchor.recover hq hn hAq hden (by exact_mod_cast e)

end StrongRudin.Quartet.Progression

#print axioms StrongRudin.Quartet.Progression.Coordinates.y_sq
#print axioms StrongRudin.Quartet.Progression.Coordinates.x_ne_anchor
#print axioms StrongRudin.Quartet.Progression.from_hits
#print axioms StrongRudin.Quartet.Progression.signed_sieve_relation
#print axioms StrongRudin.Quartet.Progression.normalized_slope
#print axioms StrongRudin.Quartet.Progression.genuine_point
#print axioms StrongRudin.Quartet.Progression.recover_unsigned
