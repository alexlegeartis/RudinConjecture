import StrongRudin.Pilot01211DyadicContent

namespace StrongRudin.Quartet.Pilot01211.DuplicateContent

private theorem sq_le {a b : Int} (h₀ : 0≤a) (h : a≤b) : a*a≤b*b :=
  Int.le_trans (Int.mul_le_mul_of_nonneg_right h h₀)
    (Int.mul_le_mul_of_nonneg_left h (Int.le_trans h₀ h))

private theorem arch_top {x z H : Int} (h : H=max x z) (hx : 0≤x) (hz : 0≤z) :
    top x z ≤ 32400*(H*H)*(H*H) := by
  have hxH : x≤H := h.symm ▸ Int.le_max_left x z
  have hzH : z≤H := h.symm ▸ Int.le_max_right x z
  have nx : 0≤x*x := Int.mul_nonneg hx hx
  have nz : 0≤z*z := Int.mul_nonneg hz hz
  have nh : 0≤H*H := Int.mul_nonneg (Int.le_trans hx hxH) (Int.le_trans hx hxH)
  have a := sq_le hx hxH
  have b := Int.mul_le_mul_of_nonneg_left (sq_le hz hzH) (show (0:Int)≤180 by decide)
  let T := 180*(H*H)
  let r := x*x-180*(z*z)
  have lo : -T≤r := by dsimp [T,r] at *; omega
  have hi : r≤T := by dsimp [T,r] at *; omega
  have hi' : r*r≤T*T := by
    by_cases rr : 0≤r
    · exact sq_le rr hi
    · have d := sq_le (a := -r) (b := T) (by omega) (by omega)
      simpa only [Int.neg_mul_neg] using d
  unfold top
  change (x*x-180*z*z)^2 ≤ _
  have hr : x*x-180*z*z = r := by dsimp [r]; rw [Int.mul_assoc]
  rw [hr,Int.pow_succ,Int.pow_one]
  have et : T*T=32400*(H*H)*(H*H) := by dsimp [T]; grind
  rwa [←et]

private theorem arch_bot {x z H : Int} (h : H=max x z) (hx : 0≤x) (hz : 0≤z) :
    bot x z ≤ 840*(H*H)*(H*H) := by
  have ih : x≤H := h.symm ▸ Int.le_max_left x z
  have jh : z≤H := h.symm ▸ Int.le_max_right x z
  have H0 : 0≤H := Int.le_trans hx ih
  have x9 : x+9*z ≤ 10*H := by omega
  have x20 : x+20*z ≤ 21*H := by omega
  have mul {a b c d : Int} (ab : a≤b) (cd : c≤d) (a0 : 0≤a) (c0 : 0≤c) :
      a*c≤b*d :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_right ab c0)
      (Int.mul_le_mul_of_nonneg_left cd (Int.le_trans a0 ab))
  have tail := mul (mul (mul (Int.mul_le_mul_of_nonneg_left ih (by decide : (0:Int)≤4))
    jh (by omega) hz) x9 (Int.mul_nonneg (by omega) hz) (by omega))
      x20 (Int.mul_nonneg (Int.mul_nonneg (by omega) hz) (by omega)) (by omega)
  unfold bot
  have ex : 4*H*H*(10*H)*(21*H)=840*(H*H)*(H*H) := by
    clear h ih jh tail x9 x20 hx hz H0
    grind
  rwa [←ex]

theorem raw_arch_bounds {x z : Int} (hx : 0<x) (hz : 0<z) :
    let H := max x z
    H^4 ≤ 4 * max (top x z) (bot x z) ∧
    max (top x z) (bot x z) ≤ 32400 * H^4 := by
  let H := max x z
  let M := max (top x z) (bot x z)
  have ix : top x z≤M := Int.le_max_left _ _
  have iz : bot x z≤M := Int.le_max_right _ _
  have H0 : 0≤H := Int.le_trans (show 0≤x by omega) (Int.le_max_left _ _)
  have eq : H^4=(H*H)*(H*H) := by grind
  change H^4 ≤ 4*M ∧ M≤32400*H^4
  refine ⟨?_,?_⟩
  · by_cases xz : x≤z
    · have h : H=z := Int.max_eq_right xz
      rw [h]
      have hh : x*x≤z*z := sq_le (by omega) xz
      have r : z*z ≤ (180*z*z-x*x) := by
        have z0 : 0≤z*z := Int.mul_nonneg (by omega) (by omega)
        rw [Int.mul_assoc]
        omega
      have rz := sq_le (Int.mul_nonneg (by omega : 0≤z) (by omega)) r
      have a : z^4≤top x z := by
        unfold top
        have ea : z^4=(z*z)*(z*z) := by grind
        have eb : (x*x-180*z*z)^2=(180*z*z-x*x)*(180*z*z-x*x) := by grind
        rw [ea,eb]
        exact rz
      have p : 0≤M := Int.le_trans (Int.pow_nonneg (by omega : 0≤z)) (Int.le_trans a ix)
      omega
    · have zx : z≤x := by omega
      have h : H=x := Int.max_eq_left zx
      rw [h]
      by_cases far : 20*z ≤ x
      · have zz := sq_le (a := 20*z) (b := x) (by omega) far
        have bound : 400*(z*z) ≤ x*x := by
          have e : (20*z)*(20*z)=400*(z*z) := by grind
          rwa [←e]
        have t : x*x≤2*(x*x-180*z*z) := by
          rw [Int.mul_assoc]
          have z0 : 0≤z*z := Int.mul_nonneg (by omega) (by omega)
          omega
        have e := sq_le (Int.mul_nonneg (by omega : 0≤x) (by omega)) t
        have d : x^4≤4*top x z := by
          have h4 : (x*x)*(x*x)=x^4 := by grind
          have m4 : (2*(x*x-180*z*z))*(2*(x*x-180*z*z))=4*top x z := by unfold top; grind
          rwa [h4,m4] at e
        exact Int.le_trans d (Int.mul_le_mul_of_nonneg_left ix (by decide))
      · have h1 : x^3 ≤ 20*(x*x*z) := by
          have xx : 0≤x*x := Int.mul_nonneg (by omega) (by omega)
          have t := Int.mul_le_mul_of_nonneg_left (show x≤20*z by omega) xx
          rw [show x^3=x*x*x by grind,← show x*x*(20*z)=20*(x*x*z) by grind]
          exact t
        have h2 : 2*x≤x+20*z := by omega
        have t := Int.mul_le_mul_of_nonneg_left h2
          (Int.mul_nonneg (Int.mul_nonneg (by omega : 0≤4*x) (by omega : 0≤z))
            (by omega : 0≤x+9*z))
        have pp : 0≤4*x*z*(2*x) := Int.mul_nonneg (Int.mul_nonneg (by omega : 0≤4*x) (by omega : 0≤z)) (by omega)
        have t2 := Int.mul_le_mul_of_nonneg_right (show x≤x+9*z by omega) pp
        have h3 : 8*(x*x*z)*x ≤ bot x z := by
          unfold bot
          have e1 : 8*(x*x*z)*x = x*(4*x*z*(2*x)) := by grind
          have e2 : (x+9*z)*(4*x*z*(2*x))=4*x*z*(x+9*z)*(2*x) := by grind
          rw [← e1,e2] at t2
          exact Int.le_trans t2 t
        have t3 := Int.mul_le_mul_of_nonneg_right h1 (show 0≤x by omega)
        have h4 : x^4 ≤ 20*((x*x*z)*x) := by
          have e1 : x^3*x=x^4 := by grind
          have e2 : 20*(x*x*z)*x=20*((x*x*z)*x) := by grind
          rwa [e1,e2] at t3
        have p : 0≤(x*x*z)*x :=
          Int.mul_nonneg (Int.mul_nonneg (Int.mul_nonneg (by omega : 0≤x) (by omega))
            (by omega : 0≤z)) (by omega)
        rw [Int.mul_assoc 8] at h3
        omega
  · have a := arch_top (x:=x) (z:=z) (H:=H) rfl (by omega) (by omega)
    have b := arch_bot (x:=x) (z:=z) (H:=H) rfl (by omega) (by omega)
    have non : 0≤(H*H)*(H*H) := Int.mul_nonneg (Int.mul_nonneg H0 H0) (Int.mul_nonneg H0 H0)
    rw [eq]
    change max (top x z) (bot x z) ≤ 32400 * (H*H*(H*H))
    have e1 : 32400*(H*H)*(H*H)=32400*(H*H*(H*H)) := by grind
    have e2 : 840*(H*H)*(H*H)=840*(H*H*(H*H)) := by grind
    rw [e1] at a
    rw [e2] at b
    exact Int.max_le.mpr ⟨a,Int.le_trans b (by omega)⟩

def reducedHeight (x z : Int) : Int :=
  let g : Int := Int.gcd (top x z) (bot x z)
  max (top x z/g) (bot x z/g)

theorem reduced_arch_bounds {x z u v : Int} (hx : 0<x) (hz : 0<z)
    (prim : u*x+v*z=1) :
    let H := max x z
    H^4 ≤ 15681600*reducedHeight x z ∧ reducedHeight x z≤32400*H^4 := by
  let g : Int := Int.gcd (top x z) (bot x z)
  let H := max x z
  let R := reducedHeight x z
  let M := max (top x z) (bot x z)
  have botpos : 0<bot x z := by
    unfold bot
    exact Int.mul_pos (Int.mul_pos (Int.mul_pos (by omega : 0<4*x) hz) (by omega)) (by omega)
  have g0 : 0<g := by
    have hg := Int.gcd_pos_of_ne_zero_right (top x z) (Int.ne_of_gt botpos)
    omega
  have a : g∣top x z := Int.gcd_dvd_left _ _
  have b : g∣bot x z := Int.gcd_dvd_right _ _
  have ar : top x z/g*g=top x z := Int.ediv_mul_cancel a
  have br : bot x z/g*g=bot x z := Int.ediv_mul_cancel b
  have E : R*g=M := by
    change max (top x z/g) (bot x z/g)*g = max (top x z) (bot x z)
    by_cases h : top x z/g≤bot x z/g
    · have h' := Int.mul_le_mul_of_nonneg_right h (show 0≤g by omega)
      rw [ar,br] at h'
      rw [Int.max_eq_right h,Int.max_eq_right h',br]
    · have hh : bot x z/g≤top x z/g := by omega
      have h' := Int.mul_le_mul_of_nonneg_right hh (show 0≤g by omega)
      rw [ar,br] at h'
      rw [Int.max_eq_left hh,Int.max_eq_left h',ar]
  have r0 : 0≤R := by
    by_cases h : 0≤R
    · exact h
    · have k := Int.mul_nonpos_of_nonpos_of_nonneg (show R≤0 by omega) (show 0≤g by omega)
      rw [E] at k
      have bM : bot x z≤M := Int.le_max_right _ _
      omega
  have hg := Int.le_of_dvd (by decide : (0:Int)<3920400) (common_dvd_3920400 prim a b)
  have rs := raw_arch_bounds hx hz
  change H^4≤4*M ∧ M≤32400*H^4 at rs
  have upperM := Int.mul_le_mul_of_nonneg_left hg r0
  have lowerM := Int.mul_le_mul_of_nonneg_left (show 1≤g by omega) r0
  rw [E] at upperM lowerM
  change H^4≤15681600*R ∧ R≤32400*H^4
  constructor
  · have hm := Int.mul_le_mul_of_nonneg_left upperM (by decide : (0:Int)≤4)
    refine Int.le_trans rs.1 (Int.le_trans hm ?_)
    have eq : 4*(R*3920400)=15681600*R := by grind
    rw [eq]
    exact Int.le_refl _
  · rw [Int.mul_one] at lowerM
    exact Int.le_trans lowerM rs.2

#print axioms reduced_arch_bounds

#print axioms raw_arch_bounds
end StrongRudin.Quartet.Pilot01211.DuplicateContent
