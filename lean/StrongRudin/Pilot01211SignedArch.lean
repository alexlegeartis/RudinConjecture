import StrongRudin.Pilot01211PositiveHeight
namespace StrongRudin.Quartet.Pilot01211.DuplicateContent

private theorem mono {a b c d : Int} (ha : 0≤a) (hc : 0≤c) (h₁ : a≤b) (h₂ : c≤d) :
    a*c≤b*d :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right h₁ hc)
    (Int.mul_le_mul_of_nonneg_left h₂ (Int.le_trans ha h₁))

/-- Exact archimedean lower bound on the other real component of y²=x(x+9)(x+20). -/
theorem negative_arch_lower {t z : Int} (hz : 0<z) (h₀ : 9*z≤t) (h₁ : t≤20*z) :
    t^4 ≤ 64*max (top (-t) z) (bot (-t) z) := by
  have t0 : 0≤t := by omega
  have z0 : 0≤z := by omega
  have M0 : 0≤max (top (-t) z) (bot (-t) z) := by
    apply Int.le_trans _ (Int.le_max_left _ _)
    unfold top
    rw [Int.pow_succ, Int.pow_one]
    by_cases r : 0≤((-t)*(-t)-180*z*z)
    · exact Int.mul_nonneg r r
    · exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  have L : top (-t) z≤max (top (-t) z) (bot (-t) z) := Int.le_max_left _ _
  have R : bot (-t) z≤max (top (-t) z) (bot (-t) z) := Int.le_max_right _ _
  by_cases early : t≤12*z
  · have sq := mono t0 t0 early early
    have sq' : t*t≤144*(z*z) := by
      rw [show (12*z)*(12*z)=144*(z*z) by grind] at sq
      exact sq
    have A : 0≤t*t := Int.mul_nonneg t0 t0
    have B : t*t≤4*(180*(z*z)-t*t) := by omega
    have Q := mono A A B B
    have F : (t*t)*(t*t)=t^4 := by grind
    have G : (4*(180*(z*z)-t*t))*(4*(180*(z*z)-t*t))=16*top (-t) z := by
      unfold top
      grind
    rw [F,G] at Q
    omega
  · by_cases late : 15*z≤t
    · have a0 : 0≤15*z := by omega
      have sq := mono a0 a0 late late
      have sq' : 225*(z*z)≤t*t := by
        rw [show (15*z)*(15*z)=225*(z*z) by grind] at sq
        exact sq
      have A : 0≤t*t := Int.mul_nonneg t0 t0
      have B : t*t≤5*(t*t-180*(z*z)) := by omega
      have Q := mono A A B B
      have F : (t*t)*(t*t)=t^4 := by grind
      have G : (5*(t*t-180*(z*z)))*(5*(t*t-180*(z*z)))=25*top (-t) z := by
        unfold top
        grind
      rw [F,G] at Q
      omega
    · have a0 : 0≤3*z := by omega
      have b0 : 0≤5*z := by omega
      have P := mono a0 b0 (show 3*z≤t-9*z by omega) (show 5*z≤20*z-t by omega)
      rw [show (3*z)*(5*z)=15*(z*z) by grind] at P
      have tt := mono t0 t0 (show t≤15*z by omega) (show t≤15*z by omega)
      have ttt := mono (Int.mul_nonneg t0 t0) t0 tt (show t≤15*z by omega)
      have a : t^4≤3375*(t*z*z*z) := by
        have TT := Int.mul_le_mul_of_nonneg_left ttt t0
        rwa [show t*(t*t*t)=t^4 by grind,
          show t*((15*z)*(15*z)*(15*z))=3375*(t*z*z*z) by grind] at TT
      have b : 60*(t*z*z*z)≤bot (-t) z := by
        have pp := Int.mul_le_mul_of_nonneg_left P
          (Int.mul_nonneg (Int.mul_nonneg (by decide : (0:Int)≤4) t0) z0)
        rwa [show (4*t*z)*(15*(z*z))=60*(t*z*z*z) by grind,
             show (4*t*z)*((t-9*z)*(20*z-t))=bot (-t) z by unfold bot; grind] at pp
      have w0 : 0≤t*z*z*z := Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg t0 z0) z0) z0
      omega

#print axioms negative_arch_lower
end StrongRudin.Quartet.Pilot01211.DuplicateContent
