import StrongRudin.QuartetProgressionChord

/-! Explicit affine halving for the square factors obtained on P-T.
This concerns coordinate-level operations, independent of any global
descent, height, or finite search. -/
namespace StrongRudin.Quartet.Progression

open Addition

def tangentSlope (u v X Y : ℚ) : ℚ :=
    (3*X^2+2*(u+v)*X+u*v)/(2*Y)

def tangentX (u v X Y : ℚ) : ℚ :=
    tangentSlope u v X Y ^ 2 - 2*X-u-v

def tangentY (u v X Y : ℚ) : ℚ :=
    -(chordLine X Y (tangentSlope u v X Y) (tangentX u v X Y))

private theorem halves_from_signed_roots {u v x y r s t : ℚ}
    (hu : 0 < u) (huv : u < v)
    (e0 : r^2=x) (e1 : s^2=x+u) (e2 : t^2=x+v) (prod : r*s*t = -y) :
    ∃ X Y : ℚ, Y ≠ 0 ∧ Y^2=cubic u v X ∧
      tangentX u v X Y = x ∧ tangentY u v X Y = y := by
  let A := r+s
  let B := s+t
  let C := t+r
  let f := r+s+t
  let g := r*s+s*t+t*r
  let X := x+g
  let Y := -y-f*g
  have hA : A ≠ 0 := by
    intro h
    have hh : r^2-s^2 = 0 := (show r^2-s^2 = A*(r-s) by dsimp [A]; ring).trans (by simp [h])
    linarith only [hh,e0,e1,hu]
  have hB : B ≠ 0 := by
    intro h
    have hh : s^2-t^2 = 0 := (show s^2-t^2 = B*(s-t) by dsimp [B]; ring).trans (by simp [h])
    linarith only [hh,e1,e2,huv]
  have hC : C ≠ 0 := by
    intro h
    have hh : t^2-r^2 = 0 := (show t^2-r^2 = C*(t-r) by dsimp [C]; ring).trans (by simp [h])
    linarith only [hh,e0,e2,hu.trans huv]
  have J0 : X=A*C := by
    dsimp [X,g,A,C]
    linear_combination -e0
  have J1 : X+u=A*B := by
    dsimp [X,g,A,B]
    linear_combination -e1
  have J2 : X+v=B*C := by
    dsimp [X,g,B,C]
    linear_combination -e2
  have JY : Y=-(A*B*C) := by
    dsimp [Y,f,g,A,B,C]
    linear_combination -prod
  have Y0 : Y ≠ 0 := by
    rw [JY,neg_ne_zero]
    exact mul_ne_zero (mul_ne_zero hA hB) hC
  have YC : Y^2=cubic u v X := by
    unfold cubic
    rw [J2,J1,J0,JY]
    ring
  have D : 3*X^2+2*(u+v)*X+u*v = (X+u)*(X+v)+X*(X+v)+X*(X+u) := by ring
  have M : tangentSlope u v X Y = -f := by
    unfold tangentSlope
    apply (div_eq_iff (mul_ne_zero (by norm_num) Y0)).2
    rw [D,J1,J2,J0,JY]
    dsimp [A,B,C,f]
    ring
  have XX : tangentX u v X Y = x := by
    unfold tangentX
    rw [M]
    dsimp [f,g,X]
    linear_combination e0+e1+e2
  refine ⟨X,Y,Y0,YC,XX,?_⟩
  unfold tangentY chordLine
  rw [XX,M]
  dsimp [X,Y]
  ring

/-- Three square factors are sufficient for exact halving by the
tangent formula. All cases, including zero ordinate of the input,
are covered because the curve's three roots are distinct. -/
theorem affine_halving {u v x y : ℚ} (hu : 0 < u) (huv : u < v)
    (hy : y^2=cubic u v x) (hx : IsSquare x)
    (hxu : IsSquare (x+u)) (hxv : IsSquare (x+v)) :
    ∃ X Y : ℚ, Y ≠ 0 ∧ Y^2=cubic u v X ∧
      tangentX u v X Y = x ∧ tangentY u v X Y = y := by
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hxu
  obtain ⟨t,ht⟩ := hxv
  simp only [← pow_two] at hr hs ht
  have e : (r*s*t)^2=y^2 := by rw [hy, cubic, mul_pow, mul_pow, ← hr, ← hs, ← ht]
  have e' : (r*s*t-y)*(r*s*t+y)=0 := by linear_combination e
  rcases mul_eq_zero.mp e' with ep | en
  · have p : (-r)*s*t = -y := by
      rw [neg_mul,neg_mul,sub_eq_zero.mp ep]
    exact halves_from_signed_roots hu huv (by rw [neg_sq,hr]) hs.symm ht.symm p
  · have p : r*s*t = -y := by linarith only [en]
    exact halves_from_signed_roots hu huv hr.symm hs.symm ht.symm p

namespace Coordinates

variable {b c d t : ℚ}

/-- With x-coordinates distinct, the actual chord for P+(-T) is the
double of an explicit rational point. The last pair of equalities
are the genuine tangent formulas, not an assumed group-law premise. -/
theorem translated_is_double (P : Coordinates b c d t)
    (hb : 0 < b) (hbc : b < c) (hcd : c < d) (ht : t ≠ 0) :
    let u := shapeU b c d
    let v := shapeV b c d
    let z := anchorX b c
    let w := -(anchorY b c d)
    let m := chordSlope P.x z P.y w
    let X := chordRoot u v P.x z m
    let Y := -(chordLine P.x P.y m X)
    ∃ U V : ℚ, V ≠ 0 ∧ V^2=cubic u v U ∧
      tangentX u v U V = X ∧ tangentY u v U V = Y := by
  obtain ⟨hu,huv⟩ := shape_order hb hbc hcd
  obtain ⟨E,S0,SU,SV⟩ := P.translated_point hb hbc hcd ht
  exact affine_halving hu huv E S0 SU SV

end Coordinates
end StrongRudin.Quartet.Progression

#print axioms StrongRudin.Quartet.Progression.affine_halving
#print axioms StrongRudin.Quartet.Progression.Coordinates.translated_is_double
