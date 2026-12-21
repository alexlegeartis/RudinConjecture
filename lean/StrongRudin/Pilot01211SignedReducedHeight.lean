import StrongRudin.Pilot01211SignedArch

namespace StrongRudin.Quartet.Pilot01211.DuplicateContent

theorem negative_reduced_lower {t z u v : Int}
    (hz : 0<z) (h₀ : 9*z≤t) (h₁ : t≤20*z) (prim : u*(-t)+v*z=1) :
    t^4≤250905600*reducedHeight (-t) z := by
  let g : Int := Int.gcd (top (-t) z) (bot (-t) z)
  let M := max (top (-t) z) (bot (-t) z)
  let R := reducedHeight (-t) z
  have L : t^4≤64*M := negative_arch_lower hz h₀ h₁
  have tpos : 0<t := by omega
  have Mp : 0<M := by
    have positive : 0<t^4 := Int.pow_pos tpos
    omega
  have g0 : 0<g := by
    by_cases hb : bot (-t) z = 0
    · have alt : top (-t) z ≠ 0 := by intro he; simp [M,he,hb] at Mp
      have pos := Int.gcd_pos_of_ne_zero_left (bot (-t) z) alt
      omega
    · have pos := Int.gcd_pos_of_ne_zero_right (top (-t) z) hb
      omega
  have da : g∣top (-t) z := Int.gcd_dvd_left _ _
  have db : g∣bot (-t) z := Int.gcd_dvd_right _ _
  have ar := Int.ediv_mul_cancel da
  have br := Int.ediv_mul_cancel db
  have E : R*g=M := by
    change max (top (-t) z/g) (bot (-t) z/g)*g = _
    by_cases h : top (-t) z/g≤bot (-t) z/g
    · have h' := Int.mul_le_mul_of_nonneg_right h (show 0≤g by omega)
      rw [ar,br] at h'
      change _ = max (top (-t) z) (bot (-t) z)
      rwa [Int.max_eq_right h,Int.max_eq_right h']
    · have hh : bot (-t) z/g≤top (-t) z/g := by omega
      have h' := Int.mul_le_mul_of_nonneg_right hh (show 0≤g by omega)
      rw [ar,br] at h'
      change _ = max (top (-t) z) (bot (-t) z)
      rwa [Int.max_eq_left hh,Int.max_eq_left h']
  have r0 : 0≤R := by
    by_cases h : 0≤R
    · exact h
    ·
      have bad := Int.mul_nonpos_of_nonpos_of_nonneg (show R≤0 by omega) (Int.le_of_lt g0)
      rw [E] at bad
      omega
  have bound := Int.le_of_dvd (by decide : (0:Int)<3920400) (common_dvd_3920400 prim da db)
  have jump := Int.mul_le_mul_of_nonneg_left
    (Int.mul_le_mul_of_nonneg_left bound r0) (by decide : (0:Int)≤64)
  rw [E,show 64*(R*3920400)=250905600*R by grind] at jump
  exact Int.le_trans L jump

#print axioms negative_reduced_lower
end StrongRudin.Quartet.Pilot01211.DuplicateContent
