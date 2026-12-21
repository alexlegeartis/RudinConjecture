import Lean
set_option autoImplicit false
namespace StrongRudin.Quartet.Pilot01211.RecurrenceCoordinates

def cubic (x : Rat) : Rat := x*(x+9)*(x+20)
def poly (x z t : Rat) : Rat :=
  (x*z+180-t*(x+z))^2-4*x*z*(t+9)*(t+20)

set_option maxHeartbeats 0 in
theorem chord_factor (x y z w lp lm xp xm t : Rat)
    (different : x≠z) (hc : y^2=cubic x) (hd : w^2=cubic z)
    (sum_slope : lp*(x-z)=y-w) (diff_slope : lm*(x-z)=y+w)
    (sum_x : xp=lp^2-29-x-z) (diff_x : xm=lm^2-29-x-z) :
    poly x z t=(x-z)^2*(t-xm)*(t-xp) := by
  let d := (x-z)^2
  let b := (t+x+z+29)*d
  have dz : d≠0 := by
    dsimp [d]
    have e : (x-z)^2=(x-z)*(x-z) := by grind
    rw [e]
    intro z0
    have n : x-z≠0 := by grind
    exact (Rat.mul_eq_zero.mp z0).elim n n
  have sp : d*(t-xp)=b-(y-w)^2 := by
    calc
      d*(t-xp)=b-(lp*(x-z))^2 := by rw [sum_x]; unfold d b; grind
      _=b-(y-w)^2 := by rw [sum_slope]
  have sm : d*(t-xm)=b-(y+w)^2 := by
    calc
      d*(t-xm)=b-(lm*(x-z))^2 := by rw [diff_x]; unfold d b; grind
      _=b-(y+w)^2 := by rw [diff_slope]
  have G : (b-(y-w)^2)*(b-(y+w)^2)=d*poly x z t := by
    calc
      (b-(y-w)^2)*(b-(y+w)^2)=(b-y^2-w^2)^2-4*y^2*w^2 := by grind
      _=d*poly x z t := by rw [hc,hd]; unfold d b poly cubic; grind
  have H : d*poly x z t=d*(d*(t-xm)*(t-xp)) := by
    rw [← G,← sp,← sm]
    grind
  have Z : d*(poly x z t-d*(t-xm)*(t-xp))=0 := by grind
  have E := (Rat.mul_eq_zero.mp Z).resolve_left dz
  grind

set_option maxHeartbeats 0 in
theorem duplication_zero (x y m X : Rat) (hc : y^2=cubic x)
    (h : 2*y*m=3*x^2+58*x+180) (hX : X=m^2-29-2*x) :
    poly x x X=0 := by
  have q0 : (2*y)^2*X=(x^2-180)^2 := by
    rw [hX]
    calc
      (2*y)^2*(m^2-29-2*x)=((2*y)*m)^2-(2*y)^2*(29+2*x) := by grind
      _=(x^2-180)^2 := by rw [h]; unfold cubic at hc; grind
  have hc' : (2*y)^2=4*cubic x := by rw [← hc]; grind
  rw [hc'] at q0
  unfold poly cubic at *
  grind

theorem anchor_charts (x y : Rat) (hx : x≠2) :
    let p := (y-22)/(x-2)
    let m := (y+22)/(x-2)
    let Xp := p^2-31-x
    let Xm := m^2-31-x
    p*(x-2)=y-22 ∧ m*(x-2)=y+22 ∧
      p*(x-Xp)-y=-(p*(Xp-2)+22) ∧
      m*(x-Xm)-y=-(m*(Xm-2)-22) := by
  dsimp only
  have dz : x-2≠0 := by grind
  have h1 : (y-22)/(x-2)*(x-2)=y-22 := Rat.div_mul_cancel dz
  have h2 : (y+22)/(x-2)*(x-2)=y+22 := Rat.div_mul_cancel dz
  exact ⟨h1,h2,by grind,by grind⟩

#print axioms chord_factor
#print axioms duplication_zero
#print axioms anchor_charts
end StrongRudin.Quartet.Pilot01211.RecurrenceCoordinates
