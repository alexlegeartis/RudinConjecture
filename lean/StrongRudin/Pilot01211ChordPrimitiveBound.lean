import Lean
namespace StrongRudin.Quartet.Pilot01211.ChordPrimitiveBound

def linearPlus (a b : Int) : Int := a-2*b
def linearMinus (a b : Int) : Int := 2*(a-90*b)
def leading (a b : Int) : Int := (linearPlus a b)^2
def middle (a b : Int) : Int := -2*((2*a+180*b)*(a+2*b)+116*a*b)
def constant (a b : Int) : Int := (linearMinus a b)^2

theorem fixed_chord_polynomial (a b s : Int) :
    (2*a+180*b-s*(a+2*b))^2-8*a*b*(s+9)*(s+20) =
      leading a b*s^2+middle a b*s+constant a b := by
  unfold leading middle constant linearPlus linearMinus
  grind

theorem linear_content {a b : Int} (primitive : a.gcd b=1) :
    ((linearPlus a b).gcd (linearMinus a b):Int)∣176 := by
  let l := linearPlus a b
  let r := linearMinus a b
  let g : Int := Int.gcd l r
  have hl : g∣l := Int.gcd_dvd_left _ _
  have hr : g∣r := Int.gcd_dvd_right _ _
  have Ea : 180*l-2*r=176*a := by unfold l r linearPlus linearMinus; grind
  have Eb : 2*l-r=176*b := by unfold l r linearPlus linearMinus; grind
  have da : g∣176*a := Ea ▸ Int.dvd_sub (Int.dvd_mul_of_dvd_right hl) (Int.dvd_mul_of_dvd_right hr)
  have db : g∣176*b := Eb ▸ Int.dvd_sub (Int.dvd_mul_of_dvd_right hl) hr
  have dc := Int.dvd_coe_gcd da db
  rw [Int.gcd_mul_left,primitive,Nat.mul_one] at dc
  exact Int.dvd_natAbs.mp dc

theorem fixed_chord_content {a b : Int} (primitive : a.gcd b=1) :
    ((leading a b).gcd (constant a b):Int)∣30976 := by
  have p := linear_content primitive
  obtain ⟨t,ht⟩ := p
  unfold leading constant
  rw [Int.pow_gcd_pow]
  push_cast
  refine ⟨t^2,?_⟩
  have hh : (176:Int)^2 = ((Int.gcd (linearPlus a b) (linearMinus a b):Int)*t)^2 :=
    congrArg (fun k : Int => k^2) ht
  calc
    (30976:Int) = (176:Int)^2 := by decide
    _ = ((Int.gcd (linearPlus a b) (linearMinus a b):Int)*t)^2 := hh
    _ = (Int.gcd (linearPlus a b) (linearMinus a b):Int)^2*t^2 := by grind

#print axioms fixed_chord_polynomial
#print axioms linear_content
#print axioms fixed_chord_content
end StrongRudin.Quartet.Pilot01211.ChordPrimitiveBound
