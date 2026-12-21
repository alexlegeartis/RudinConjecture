import StrongRudin.QuartetThirdSlope

/-! The two actual chord-and-tangent steps for the *single* index 3,
written with integer numerators. No law about the other multiples. -/
namespace StrongRudin.Quartet.ThirdChord

def baseX (b c : Int) : Int := b*c
def baseY (b c d : Int) : Int := b*c*d
def linear (b c d : Int) : Int := b*(d-c)+c*(d-b)
def constant (b c d : Int) : Int := b*(d-c)*(c*(d-b))
def twiceX4 (b c d : Int) : Int := (ThirdSlope.shift b c d)^2
def gap4 (b c d : Int) : Int := twiceX4 b c d-4*baseX b c
def twiceY8 (b c d : Int) : Int :=
  -8*baseY b c d-(b+c+d)*gap4 b c d
def thirdNumerator (b c d : Int) : Int :=
  (ThirdSlope.shift b c d)^2-4*(d-b)*(d-c)
def chordNum (b c d : Int) : Int := twiceY8 b c d-8*baseY b c d

theorem tangent_numerator (b c d : Int) :
    3*(baseX b c)^2 + 2*linear b c d*baseX b c + constant b c d =
      baseY b c d*(b+c+d) := by
  simp only [baseX, baseY, linear, constant]
  grind

theorem tangent_abscissa (b c d : Int) :
    (b+c+d)^2-8*baseX b c-4*linear b c d = twiceX4 b c d := by
  simp only [baseX, linear, twiceX4, ThirdSlope.shift]
  grind

theorem secant_abscissa (b c d : Int) :
    (chordNum b c d)^2 -
      (gap4 b c d)^2*(twiceX4 b c d+4*baseX b c+4*linear b c d) =
      4*baseX b c*(thirdNumerator b c d)^2 := by
  simp only [chordNum, twiceY8, twiceX4, gap4, baseX, baseY, linear, thirdNumerator,
    ThirdSlope.shift]
  grind

theorem vertical (b c d : Int) (h : gap4 b c d=0) :
    twiceX4 b c d=4*baseX b c ∧ twiceY8 b c d= -8*baseY b c d := by
  exact ⟨by unfold gap4 at h; omega, by simp [twiceY8,h]⟩

/-- The single-recurrence projective pair has the same coordinates as
the chord pair, with explicit common scale. -/
theorem recurrence_scale (b c d : Int) :
    let x := baseX b c
    let y := baseY b c d
    ThirdSlope.third b c d =
      (x*y^4*(x*(thirdNumerator b c d)^2), x*y^4*(gap4 b c d)^2) := by
  dsimp only
  let X := ((b*c)^2-(b*(d-c))*(c*(d-b)))^2
  let Z := 4*(b*c)*(b*c+b*(d-c))*(b*c+c*(d-b))
  have Xeq : X = (baseY b c d)^2*twiceX4 b c d := by
    dsimp [X,baseY,twiceX4,ThirdSlope.shift]; grind
  have Zeq : Z = 4*(baseY b c d)^2 := by dsimp [Z,baseY]; grind
  have C : (b*(d-c))*(c*(d-b)) = baseX b c*((d-b)*(d-c)) := by
    unfold baseX; grind
  change ((baseX b c*X-(b*(d-c))*(c*(d-b))*Z)^2,baseX b c*(X-baseX b c*Z)^2) = _
  rw [Xeq,Zeq,C]
  have numform : thirdNumerator b c d = twiceX4 b c d-4*((d-b)*(d-c)) := by
    simp only [thirdNumerator,twiceX4]
    grind
  rw [numform]
  unfold gap4
  have facx (x y t f : Int) :
      (x*(y^2*t)-(x*f)*(4*y^2))^2=x*y^4*(x*(t-4*f)^2) := by grind
  have facz (x y t : Int) : x*(y^2*t-x*(4*y^2))^2=x*y^4*(t-4*x)^2 := by grind
  rw [facx,facz]


/-- Rational formula for the tangent slope; the only denominator here
is twice the actual ordinate of T. -/
theorem tangent_slope (b c d : Int) (hy : baseY b c d ≠ 0) :
    (3*(baseX b c : Rat)^2 + 2*(linear b c d : Rat)*(baseX b c : Rat)
      + (constant b c d : Rat))/(2*(baseY b c d : Rat)) =
      ((b:Rat)+(c:Rat)+(d:Rat))/2 := by
  have E := congrArg (fun n : Int => (n:Rat)) (tangent_numerator b c d)
  simp only [Rat.intCast_add, Rat.intCast_mul, Rat.intCast_pow, Rat.intCast_ofNat] at E
  rw [E]
  have hn : (baseY b c d : Rat) ≠ 0 := fun e => hy (Rat.intCast_eq_zero_iff.mp e)
  grind

theorem rational_twiceX (b c d : Int) :
    (((b:Rat)+(c:Rat)+(d:Rat))/2)^2 - (linear b c d : Rat) -
      (baseX b c : Rat) - (baseX b c : Rat) = (twiceX4 b c d : Rat)/4 := by
  have E := congrArg (fun n : Int => (n:Rat)) (tangent_abscissa b c d)
  simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_pow,
    Rat.intCast_ofNat] at E
  grind

theorem rational_twiceY (b c d : Int) :
    -((((b:Rat)+(c:Rat)+(d:Rat))/2) *
      ((twiceX4 b c d : Rat)/4-(baseX b c : Rat)) + (baseY b c d : Rat)) =
      (twiceY8 b c d : Rat)/8 := by
  simp only [twiceY8,gap4,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_mul,
    Rat.intCast_neg,Rat.intCast_ofNat]
  grind

theorem twiceX_ne_iff (b c d : Int) :
    ((twiceX4 b c d : Rat)/4 ≠ (baseX b c : Rat)) ↔ gap4 b c d ≠ 0 := by
  have eq : (gap4 b c d : Rat)=(twiceX4 b c d : Rat)-4*(baseX b c : Rat) := by
    simp only [gap4,Rat.intCast_sub,Rat.intCast_mul,Rat.intCast_ofNat]
  have zc := Rat.intCast_eq_zero_iff (a:=gap4 b c d)
  grind

theorem secant_slope (b c d : Int) (hg : gap4 b c d ≠ 0) :
    ((twiceY8 b c d : Rat)/8-(baseY b c d : Rat))/
      ((twiceX4 b c d : Rat)/4-(baseX b c : Rat)) =
      (chordNum b c d : Rat)/(2*(gap4 b c d : Rat)) := by
  simp only [chordNum, gap4, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_ofNat]
  have h : (twiceX4 b c d : Rat)/4 ≠ (baseX b c : Rat) := (twiceX_ne_iff b c d).mpr hg
  grind

/-- Rational x-coordinate computed by the genuine secant, after the
two coordinate equations for 2T. The vertical case is separate. -/
theorem rational_thirdX (b c d : Int) (hg : gap4 b c d ≠ 0) :
    ((chordNum b c d : Rat)/(2*(gap4 b c d : Rat)))^2 - (linear b c d : Rat) -
      (twiceX4 b c d : Rat)/4 - (baseX b c : Rat) =
    ((baseX b c : Rat)*(thirdNumerator b c d : Rat)^2)/(gap4 b c d : Rat)^2 := by
  have E := congrArg (fun n : Int => (n:Rat)) (secant_abscissa b c d)
  simp only [Rat.intCast_add, Rat.intCast_sub, Rat.intCast_mul, Rat.intCast_pow,
    Rat.intCast_ofNat] at E
  have hn : (gap4 b c d : Rat) ≠ 0 := fun e => hg (Rat.intCast_eq_zero_iff.mp e)
  grind

theorem rational_projective (b c d : Int) (hg : gap4 b c d ≠ 0) :
    let T := ThirdSlope.third b c d
    (T.1:Rat) = ((baseX b c : Rat)*(thirdNumerator b c d : Rat)^2) /
      (gap4 b c d : Rat)^2 * (T.2:Rat) := by
  dsimp only
  rw [recurrence_scale]
  simp only [Rat.intCast_mul, Rat.intCast_pow]
  have hn : (gap4 b c d : Rat) ≠ 0 := fun e => hg (Rat.intCast_eq_zero_iff.mp e)
  grind

end StrongRudin.Quartet.ThirdChord

#print axioms StrongRudin.Quartet.ThirdChord.tangent_numerator
#print axioms StrongRudin.Quartet.ThirdChord.tangent_abscissa
#print axioms StrongRudin.Quartet.ThirdChord.secant_abscissa
#print axioms StrongRudin.Quartet.ThirdChord.vertical
#print axioms StrongRudin.Quartet.ThirdChord.recurrence_scale

#print axioms StrongRudin.Quartet.ThirdChord.tangent_slope
#print axioms StrongRudin.Quartet.ThirdChord.rational_twiceX
#print axioms StrongRudin.Quartet.ThirdChord.rational_twiceY
#print axioms StrongRudin.Quartet.ThirdChord.twiceX_ne_iff
#print axioms StrongRudin.Quartet.ThirdChord.secant_slope
#print axioms StrongRudin.Quartet.ThirdChord.rational_thirdX
#print axioms StrongRudin.Quartet.ThirdChord.rational_projective
