import Lean

/-! Closed-form numerator bound for the third point of the quartet
curve. The reciprocal of the normalization scale is handled through
the coprime physical progression step, not by reducing a slope. -/
namespace StrongRudin.Quartet.ThirdSlope

def shift (b c d : Int) : Int := d-b-c
def num (b c d : Int) : Int := 8*shift b c d*(d^2-(c-b)^2)
def den (b c d : Int) : Int := ((shift b c d)^2-4*b*c)^2

private theorem double_eval (b c d : Int) :
    (b*c)^2-b*(d-c)*(c*(d-b))= -(b*c*d)*shift b c d := by
  unfold shift
  grind

/-- The first third-abscissa difference in the normalized coordinates
x(2T)=(d-b-c)^2/4. It is an identity before cancellation, also at a
zero denominator. -/
theorem ratio_identity (b c d : Int) :
    ((shift b c d)^2-4*(d-b)*(d-c))^2-den b c d = d*num b c d := by
  simp only [num,den,shift]
  grind

/-- Given the exact third-multiple slope relation, the physical
progression step is bounded uniformly across all positive dilations.
The argument uses divisibility and never divides by a possibly zero
coordinate denominator. -/
theorem step_bound {a q g e b c d : Int}
    (hq : 0<q) (hg : 0<g) (sign : e=1 ∨ e= -1)
    (base : 0<b ∧ b<c ∧ c<d ∧ b+c≤d)
    (cop : Int.gcd a q=1)
    (slope : a*num b c d = e*q*g*den b c d) :
    q ≤ 8*d^3 := by
  let δ := d^2-(c-b)^2
  have s0 : 0≤shift b c d := by unfold shift; omega
  have sd : shift b c d ≤ d := by unfold shift; omega
  have δp : 0<δ := by
    have m := Int.mul_pos (show 0<d-(c-b) by omega)
      (show 0<d+(c-b) by omega)
    have e : δ = (d-(c-b))*(d+(c-b)) := by dsimp [δ]; grind
    rw [e]; exact m
  have δd : δ≤d^2 := by
    dsimp [δ]; have h := Int.sq_nonneg (c-b); omega
  have nz : num b c d ≠ 0 := by
    intro h
    have h' : 8*shift b c d*δ=0 := h
    have hs : shift b c d=0 := by
      have h0 := Int.mul_eq_zero.mp h'
      rcases h0 with h0 | h0
      · exact (Int.mul_eq_zero.mp h0).resolve_left (by decide)
      · omega
    have hp : 0<4*b*c := Int.mul_pos (Int.mul_pos (by decide) base.1) (by omega)
    have hn : den b c d ≠ 0 := by
      unfold den
      rw [hs]
      have H : 0^2-4*b*c ≠ 0 := by simp; omega
      exact Int.pow_ne_zero H
    have he : e ≠ 0 := by rcases sign with rfl | rfl <;> decide
    rw [h,Int.mul_zero] at slope
    exact Int.mul_ne_zero (Int.mul_ne_zero (Int.mul_ne_zero he (by omega)) (by omega)) hn slope.symm
  have np : 0<num b c d := by
    have k : 0≤8*shift b c d*δ := Int.mul_nonneg (Int.mul_nonneg (by decide) s0) (by omega)
    change 0 ≤ num b c d at k
    omega
  have qd : q ∣ num b c d := by
    have qa : q ∣ a*num b c d := by
      refine ⟨e*g*den b c d,?_⟩
      rw [slope]; grind
    have qg := (Int.dvd_gcd_mul_iff_dvd_mul (k:=q) (n:=a) (m:=num b c d)).2 qa
    rwa [Int.gcd_comm q a,cop,Int.ofNat_one,Int.one_mul] at qg
  have leNum : q≤num b c d := Int.le_of_dvd np qd
  have hs := Int.mul_le_mul_of_nonneg_right sd (show 0 ≤ δ by omega)
  have hb := Int.mul_le_mul_of_nonneg_left δd (show 0 ≤ d by omega)
  have m := Int.mul_le_mul_of_nonneg_left (Int.le_trans hs hb) (by decide : (0:Int)≤8)
  have ul : num b c d≤8*d^3 := by
    change 8*shift b c d*δ ≤ 8*d^3
    rw [show 8*shift b c d*δ = 8*(shift b c d*δ) by grind,
      show 8*d^3 = 8*(d*d^2) by grind]
    exact m
  exact Int.le_trans leNum ul

/-- The actual first two steps of the homogeneous abscissa recurrence.
For index 3 the adjacent arguments are the coordinates of T and 2T. -/
def third (b c d : Int) : Int × Int :=
  let C := b*c
  let u := b*(d-c)
  let v := c*(d-b)
  let X := (C^2-u*v)^2
  let Z := 4*C*(C+u)*(C+v)
  ((C*X-u*v*Z)^2,C*(X-C*Z)^2)

/-- Cancels the common homogeneous factor, not the rational
denominator, so the bridge to the checked recurrence works uniformly. -/
theorem from_homogeneous {a E b c d : Int} (hb : 0<b) (hc : 0<c) (hd : 0<d)
    (slope : a*((third b c d).1-b*c*(third b c d).2) =
      (b*c*d)*(third b c d).2*E) :
    a*num b c d = E*den b c d := by
  let C := b*c
  let F := (d-b)*(d-c)
  let S := shift b c d
  let L := (C*d)^2
  let X := (C^2-b*(d-c)*(c*(d-b)))^2
  let Z := 4*C*(C+b*(d-c))*(C+c*(d-b))
  have xx : X=L*S^2 := by
    dsimp only [X,C,L,S]
    rw [double_eval]
    grind
  have zz : Z=4*L := by dsimp [Z,C,L]; grind
  have fc : b*(d-c)*(c*(d-b))=C*F := by dsimp [C,F]; grind
  change a*((C*X-b*(d-c)*(c*(d-b))*Z)^2-C*(C*(X-C*Z)^2)) =
    (C*d)*(C*(X-C*Z)^2)*E at slope
  rw [xx,zz,fc] at slope
  have exp1 : (C*(L*S^2)-(C*F)*(4*L))^2 = C^2*L^2*(S^2-4*F)^2 := by grind
  have exp2 : C*(L*S^2-C*(4*L))^2 = C*L^2*den b c d := by
    unfold den
    rw [show 4*b*c=4*C by rw [Int.mul_assoc]]
    change _ = C*L^2*(S^2-4*C)^2
    grind
  rw [exp1,exp2] at slope
  have id : (S^2-4*F)^2-den b c d = d*num b c d := by
    dsimp [S,F]
    have h := ratio_identity b c d
    rwa [show 4*(d-b)*(d-c)=4*((d-b)*(d-c)) by grind] at h
  have exp3 : C^2*L^2*(S^2-4*F)^2-C*(C*L^2*den b c d) =
      (C^2*L^2)*((S^2-4*F)^2-den b c d) := by grind
  rw [exp3,id] at slope
  have factor : C^2*L^2*d ≠ 0 := by
    have hC : C ≠ 0 := Int.mul_ne_zero (by omega) (by omega)
    have hL : L ≠ 0 := Int.pow_ne_zero (Int.mul_ne_zero hC (by omega))
    exact Int.mul_ne_zero (Int.mul_ne_zero (Int.pow_ne_zero hC)
      (Int.pow_ne_zero hL)) (by omega)
  apply Int.eq_of_mul_eq_mul_left factor
  calc
    (C^2*L^2*d)*(a*num b c d) = a*((C^2*L^2)*(d*num b c d)) := by ac_rfl
    _ = (C*d)*(C*L^2*den b c d)*E := slope
    _ = (C^2*L^2*d)*(E*den b c d) := by rw [show C^2 = C*C by grind]; ac_rfl

theorem step_bound_of_homogeneous {a q g e b c d : Int}
    (hq : 0<q) (hg : 0<g) (sign : e=1 ∨ e= -1)
    (base : 0<b ∧ b<c ∧ c<d ∧ b+c≤d)
    (cop : Int.gcd a q=1)
    (slope : a*((third b c d).1-b*c*(third b c d).2) =
      (b*c*d)*(third b c d).2*(e*q*g)) :
    q ≤ 8*d^3 :=
  step_bound hq hg sign base cop (from_homogeneous base.1
    (by have := base.2.1; omega) (by have := base.2.1; have := base.2.2.1; omega) slope)

end StrongRudin.Quartet.ThirdSlope

#print axioms StrongRudin.Quartet.ThirdSlope.ratio_identity
#print axioms StrongRudin.Quartet.ThirdSlope.step_bound

#print axioms StrongRudin.Quartet.ThirdSlope.step_bound_of_homogeneous
