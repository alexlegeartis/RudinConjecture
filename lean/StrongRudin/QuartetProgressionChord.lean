import StrongRudin.QuartetProgression

/-! An exact chord-level version of the passage from the three square
ratios to the point P-T. It avoids assuming any squareclass map. -/
namespace StrongRudin.Quartet.Progression

open Addition

def chordSlope (x z y w : ℚ) : ℚ := (y-w)/(x-z)
def chordRoot (u v x z m : ℚ) : ℚ := m^2-x-z-u-v
def chordLine (x y m t : ℚ) : ℚ := y+m*(t-x)

theorem chord_factor {u v x z y w m : ℚ} (hne : x ≠ z)
    (hy : y^2=cubic u v x) (hw : w^2=cubic u v z) (hm : y-w=m*(x-z)) (t : ℚ) :
    cubic u v t - chordLine x y m t ^ 2 =
      (t-x)*(t-z)*(t-chordRoot u v x z m) := by
  let k := x^2+(u+v)*x+u*v-2*y*m+m^2*x-z*chordRoot u v x z m
  have decomp (s : ℚ) : cubic u v s - chordLine x y m s^2 =
      (s-x)*((s-z)*(s-chordRoot u v x z m)+k) := by
    unfold chordLine cubic chordRoot
    unfold cubic at hy
    dsimp only [k, chordRoot]
    linear_combination -hy
  have linez : chordLine x y m z = w := by
    unfold chordLine
    linarith only [hm, show m*(z-x) = -(m*(x-z)) by ring]
  have eq := decomp z
  rw [linez, hw, sub_self, sub_self, zero_mul, zero_add] at eq
  have k0 : k = 0 := (mul_eq_zero.mp eq.symm).resolve_left (sub_ne_zero.mpr hne.symm)
  simpa only [k0, add_zero, mul_assoc] using decomp t

/-- Evaluating the chord at a cubic root e gives an explicit rational
square root of the translated abscissa minus e. -/
theorem chord_shift_isSquare {u v x z y w m e r : ℚ}
    (hne : x ≠ z) (hy : y^2=cubic u v x) (hw : w^2=cubic u v z)
    (hm : y-w=m*(x-z)) (he : cubic u v e = 0)
    (hr : x-e=(z-e)*r^2) (hden : (z-e)*r ≠ 0) :
    IsSquare (chordRoot u v x z m-e) := by
  have eq := chord_factor hne hy hw hm e
  rw [he] at eq
  set z' := chordRoot u v x z m
  refine ⟨chordLine x y m e / ((z-e)*r), ?_⟩
  symm
  rw [← pow_two, div_pow, div_eq_iff (pow_ne_zero _ hden)]
  linear_combination -eq + (e-z)*(e-z')*hr

namespace Coordinates

variable {b c d t : ℚ}

/-- This packages affine coordinates of the chord sum with -T and the
three square witnesses which an explicit halving formula consumes. -/
theorem translated_point (P : Coordinates b c d t)
    (hb : 0 < b) (hbc : b < c) (hcd : c < d) (ht : t ≠ 0) :
    let u := shapeU b c d
    let v := shapeV b c d
    let z := anchorX b c
    let w := -(anchorY b c d)
    let m := chordSlope P.x z P.y w
    let X := chordRoot u v P.x z m
    let Y := -(chordLine P.x P.y m X)
    Y^2 = cubic u v X ∧ IsSquare X ∧ IsSquare (X+u) ∧ IsSquare (X+v) := by
  dsimp only
  let u := shapeU b c d
  let v := shapeV b c d
  let z := anchorX b c
  let w := -(anchorY b c d)
  let m := chordSlope P.x z P.y w
  let X := chordRoot u v P.x z m
  change (-(chordLine P.x P.y m X))^2 = cubic u v X ∧
    IsSquare X ∧ IsSquare (X+u) ∧ IsSquare (X+v)
  have hne : P.x ≠ z := P.x_ne_anchor hb hbc hcd ht
  have hm : P.y-w=m*(P.x-z) := by
    dsimp only [m,chordSlope]
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hne)]
  have hw : w^2 = cubic u v z := by
    dsimp [w,u,v,z]
    rw [neg_sq]
    exact anchor_eq b c d
  have ch := chord_factor hne P.y_sq hw hm X
  change cubic u v X - chordLine P.x P.y m X ^ 2 =
    (X-P.x)*(X-z)*(X-X) at ch
  have hx : (-(chordLine P.x P.y m X))^2 = cubic u v X := by
    rw [neg_sq]
    exact (sub_eq_zero.mp (ch.trans (by simp))).symm
  have hc := hb.trans hbc
  obtain ⟨fd,fc,fb⟩ := P.factors
  have f0 : P.x-0 = (z-0)*P.rd^2 := by simpa [z,anchorX] using fd
  have fu : P.x-(-u) = (z-(-u))*P.rc^2 := by
    rw [sub_neg_eq_add,sub_neg_eq_add]
    exact fc.trans (by rw [show z+u = b*d by unfold z u anchorX shapeU; ring])
  have fv : P.x-(-v) = (z-(-v))*P.rb^2 := by
    rw [sub_neg_eq_add,sub_neg_eq_add]
    exact fb.trans (by rw [show z+v = c*d by unfold z v anchorX shapeV; ring])
  have nz : 0 < z := mul_pos hb hc
  have nu : 0 < u := (shape_order hb hbc hcd).1
  have nv := nu.trans (shape_order hb hbc hcd).2
  have H0 : cubic u v 0=0 := by simp [cubic]
  have HU : cubic u v (-u)=0 := by simp [cubic]
  have HV : cubic u v (-v)=0 := by simp [cubic]
  have d0 : (z-0)*P.rd ≠ 0 := mul_ne_zero (by simpa using nz.ne') P.rd_ne
  have du : (z-(-u))*P.rc ≠ 0 :=
    mul_ne_zero (by simpa using (add_pos nz nu).ne') P.rc_ne
  have dv : (z-(-v))*P.rb ≠ 0 :=
    mul_ne_zero (by simpa using (add_pos nz nv).ne') P.rb_ne
  refine ⟨hx, ?_, ?_, ?_⟩
  · simpa [X] using chord_shift_isSquare hne P.y_sq hw hm H0 f0 d0
  · simpa [X] using chord_shift_isSquare hne P.y_sq hw hm HU fu du
  · simpa [X] using chord_shift_isSquare hne P.y_sq hw hm HV fv dv

end Coordinates
end StrongRudin.Quartet.Progression

#print axioms StrongRudin.Quartet.Progression.chord_factor
#print axioms StrongRudin.Quartet.Progression.chord_shift_isSquare
#print axioms StrongRudin.Quartet.Progression.Coordinates.translated_point
