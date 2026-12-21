import StrongRudin.Pilot01211SignedReducedHeight

namespace StrongRudin.Quartet.Pilot01211.DuplicateContent

private theorem mono {a b c d : Int} (ha : 0≤a) (hc : 0≤c) (h₁ : a≤b) (h₂ : c≤d) :
    a*c≤b*d :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right h₁ hc)
    (Int.mul_le_mul_of_nonneg_left h₂ (Int.le_trans ha h₁))

theorem negative_reduced_upper {t z : Int} (hz : 0<z) (h₀ : 9*z≤t) (h₁ : t≤20*z) :
    reducedHeight (-t) z≤32400*t^4 := by
  have z0 : 0≤z := by omega
  have t0 : 0≤t := by omega
  have zt : z≤t := by omega
  have tt : 0≤t*t := Int.mul_nonneg t0 t0
  have zz : 0≤z*z := Int.mul_nonneg z0 z0
  have zzt := mono z0 z0 zt zt
  let D := t*t-180*(z*z)
  have Dlo : -180*(t*t)≤D := by dsimp [D]; omega
  have Dhi : D≤180*(t*t) := by dsimp [D]; omega
  have D2 : D*D≤(180*(t*t))*(180*(t*t)) := by
    by_cases h : 0≤D
    · exact mono h h Dhi Dhi
    · have k := mono (show 0≤-D by omega) (show 0≤-D by omega)
          (show -D≤180*(t*t) by omega) (show -D≤180*(t*t) by omega)
      simpa only [Int.neg_mul_neg] using k
  have topE : top (-t) z=D*D := by unfold top D; grind
  have botE : bot (-t) z=4*t*z*(t-9*z)*(20*z-t) := by unfold bot; grind
  have T : top (-t) z≤32400*t^4 := by
    rw [topE,← show (180*(t*t))*(180*(t*t))=32400*t^4 by grind]
    exact D2
  have L : 0≤bot (-t) z := by
    rw [botE]
    exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) t0) z0)
      (by omega)) (by omega)
  have U : bot (-t) z≤80*t^4 := by
    rw [botE,← show 4*t*t*t*(20*t)=80*t^4 by grind]
    apply mono
    · exact Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) t0) z0) (by omega)
    · omega
    · exact mono (Int.mul_nonneg (Int.mul_nonneg (by decide) t0) z0) (by omega)
        (mono (Int.mul_nonneg (by decide) t0) z0 (Int.le_refl _) zt) (by omega)
    · omega
  have Tp : 0≤top (-t) z := by
    rw [topE]
    by_cases h : 0≤D
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  let g : Int := Int.gcd (top (-t) z) (bot (-t) z)
  change max (top (-t) z/g) (bot (-t) z/g)≤_
  exact Int.max_le.mpr ⟨Int.le_trans (Int.ediv_le_self g Tp) T,
    Int.le_trans (Int.ediv_le_self g L) (Int.le_trans U (by
      have k : 0≤t^4 := Int.pow_nonneg t0
      omega))⟩

theorem nonzero_real_primitive_height {x z u v : Int}
    (hz : 0<z) (hx : x≠0) (real : 0≤x*(x+9*z)*(x+20*z))
    (prim : u*x+v*z=1) :
    let H := max (x.natAbs:Int) z
    H^4≤250905600*reducedHeight x z ∧ reducedHeight x z≤32400*H^4 := by
  dsimp only
  by_cases hp : 0<x
  · rw [Int.natAbs_of_nonneg (Int.le_of_lt hp)]
    have b := reduced_arch_bounds hp hz prim
    dsimp only at b
    constructor
    · have hR : 0≤reducedHeight x z := by
        have hH : 0≤(max x z)^4 := Int.pow_nonneg (Int.le_trans (by omega) (Int.le_max_left _ _))
        omega
      exact Int.le_trans b.1 (by omega)
    · exact b.2
  · have neg : x<0 := by omega
    have lo : -20*z≤x := by
      by_cases h : -20*z≤x
      · exact h
      · have m := Int.mul_neg_of_pos_of_neg
          (Int.mul_pos_of_neg_of_neg neg (show x+9*z<0 by omega))
          (show x+20*z<0 by omega)
        omega
    have hi : x≤ -9*z := by
      by_cases h : x≤ -9*z
      · exact h
      · have m := Int.mul_neg_of_neg_of_pos
          (Int.mul_neg_of_neg_of_pos neg (show 0<x+9*z by omega))
          (show 0<x+20*z by omega)
        omega
    have A : (x.natAbs:Int) = -x := by
      rw [← Int.natAbs_neg x, Int.natAbs_of_nonneg (show 0≤ -x by omega)]
    rw [A,Int.max_eq_left (show z≤ -x by omega)]
    have pr : u*(-(-x))+v*z=1 := by simpa only [Int.neg_neg] using prim
    have L := negative_reduced_lower (t:= -x) hz (by omega) (by omega) pr
    have U := negative_reduced_upper (t:= -x) hz (by omega) (by omega)
    simpa only [Int.neg_neg] using And.intro L U

#print axioms negative_reduced_upper
#print axioms nonzero_real_primitive_height
end StrongRudin.Quartet.Pilot01211.DuplicateContent
