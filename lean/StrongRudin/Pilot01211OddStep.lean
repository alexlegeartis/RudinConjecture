import Lean
set_option autoImplicit false
namespace StrongRudin.Quartet.Pilot01211.OddStep
abbrev Hom := Int × Int × Int
def residual (X Y Z : Int) : Int := Y^2*Z-X*(X+9*Z)*(X+20*Z)
def h (X Z : Int) : Int := X-2*Z
def l (Y Z : Int) : Int := Y-22*Z
def step (X Y Z : Int) : Hom :=
  let H := h X Z
  let L := l Y Z
  let A := Z*L^2-(31*Z+X)*H^2
  let B := Z*H^2
  (A*H,L*(2*B-A)-22*H*B,B*H)

set_option maxHeartbeats 0 in
theorem residual_step (X Y Z : Int) :
    let p := step X Y Z
    residual p.1 p.2.1 p.2.2 = residual X Y Z * (h X Z)^5 * (p.1-2*p.2.2) := by
  unfold residual step h l
  dsimp only
  grind

theorem step_on_curve {X Y Z : Int} (hc : residual X Y Z=0) :
    let p := step X Y Z
    residual p.1 p.2.1 p.2.2=0 := by
  dsimp only
  rw [residual_step,hc]
  simp

theorem step_den_nonzero {X Y Z : Int} (hz : Z≠0) (hx : X≠2*Z) :
    (step X Y Z).2.2 ≠ 0 := by
  unfold step h
  dsimp only
  have H : X-2*Z ≠ 0 := by omega
  have hp : (X-2*Z)^2 ≠ 0 := by
    have e : (X-2*Z)^2=(X-2*Z)*(X-2*Z) := by grind
    rw [e]
    exact Int.mul_ne_zero H H
  exact Int.mul_ne_zero (Int.mul_ne_zero hz hp) H

/-- Rational lift expressed by cross-multiplied labels, without normalization. -/
theorem rational_labels (X Y Z x y m x' y' : Rat)
    (hx : x*Z=X) (hy : y*Z=Y)
    (hm : m*(x-2)=y-22)
    (ha : x'=m^2-31-x) (hb : y'=m*(2-x')-22) :
    let H := X-2*Z
    let L := Y-22*Z
    let A := Z*L^2-(31*Z+X)*H^2
    let B := Z*H^2
    A*H=x'*(B*H) ∧ L*(2*B-A)-22*H*B=y'*(B*H) := by
  dsimp only
  have line : m*(X-2*Z)=Y-22*Z := by grind
  let H := X-2*Z
  let L := Y-22*Z
  have step : m*H=L := line
  have ex : Z*L^2-(31*Z+X)*H^2=x'*(Z*H^2) := by
    rw [← step,← hx,ha]
    grind
  constructor
  · change (Z*L^2-(31*Z+X)*H^2)*H=x'*(Z*H^2*H)
    rw [ex]
    grind
  · change L*(2*(Z*H^2)-(Z*L^2-(31*Z+X)*H^2))-22*H*(Z*H^2)=y'*(Z*H^2*H)
    rw [ex,← step,hb]
    grind

def Labels (P : Hom) (x y : Rat) : Prop :=
    x*(P.2.2:Rat)=(P.1:Rat) ∧ y*(P.2.2:Rat)=(P.2.1:Rat)

theorem add_labels {X Y Z : Int} {x y m x' y' : Rat}
    (hP : Labels (X,Y,Z) x y) (line : m*(x-2)=y-22)
    (hx' : x'=m^2-31-x) (hy' : y'=m*(2-x')-22) :
    Labels (step X Y Z) x' y' := by
  have H := rational_labels (X:Rat) (Y:Rat) (Z:Rat) x y m x' y' hP.1 hP.2 line hx' hy'
  unfold Labels step h l
  dsimp only
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_pow,Rat.intCast_ofNat]
  exact ⟨H.1.symm,H.2.symm⟩

def run (P : Hom) : Nat → Hom
  | 0 => P
  | n+1 => let Q := run P n; step Q.1 Q.2.1 Q.2.2

theorem checked_initial_trace :
    Labels (run (16, -120, 1) 1) (2738/49) (179894/343) ∧
    Labels (run (16, -120, 1) 2) (361/3600) (-925091/216000) ∧
    Labels (run (16, -120, 1) 3) (153020018/954529) (-2063065863034/932574833) := by
  unfold Labels
  decide +kernel

/-- Any finite supplied secant trace lifts to the integer recurrence.
No assumption of an everywhere-defined affine chart is made. -/
theorem finite_trace (P : Hom) (x y m : Nat → Rat) (n : Nat)
    (hz : P.2.2 ≠ 0) (hc : residual P.1 P.2.1 P.2.2=0)
    (h0 : Labels P (x 0) (y 0))
    (hcurve : ∀ i<n, x i≠2 ∧ m i*(x i-2)=y i-22 ∧
      x (i+1)=m i^2-31-x i ∧ y (i+1)=m i*(2-x (i+1))-22) :
    let Q := run P n
    Labels Q (x n) (y n) ∧ Q.2.2≠0 ∧ residual Q.1 Q.2.1 Q.2.2=0 := by
  induction n with
  | zero => exact ⟨h0,hz,hc⟩
  | succ n ih =>
    obtain ⟨hL,hz',hc'⟩ := ih (fun i hi => hcurve i (Nat.lt_trans hi (Nat.lt_succ_self n)))
    obtain ⟨hne,hm,hx,hy⟩ := hcurve n (Nat.lt_succ_self n)
    let Q := run P n
    have hneq : Q.1≠2*Q.2.2 := by
      intro e
      have el : x n*(Q.2.2:Rat)=(Q.1:Rat) := hL.1
      rw [e,Rat.intCast_mul,Rat.intCast_ofNat] at el
      have nz : (Q.2.2:Rat)≠0 := by
        intro H
        exact hz' (Rat.intCast_inj.mp H)
      apply hne
      grind
    exact ⟨add_labels hL hm hx hy,step_den_nonzero hz' hneq,step_on_curve hc'⟩

def P7 : Hom :=
  (4655857375254976343182,-39151528441709252512922,952505693454373324631)

theorem checked_7_to_9 :
    Labels P7 (473198988735362/96808105270321) (-39151528441709252512922/952505693454373324631) ∧
    Labels (run P7 1) (5441347831325963041/12323424359246400)
      (13108737606768975940228085039/1368034675670353370688000) ∧
    Labels (run P7 2) (158650383762043484256002/303080506049072111788561)
      (1687723208770669422224730415150640762/166854147181099820518941593264013191) ∧
    (run P7 2).2.2 ≠ 0 := by
  unfold Labels
  decide +kernel

end StrongRudin.Quartet.Pilot01211.OddStep
