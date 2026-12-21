import Lean

namespace StrongRudin.Quartet.Pilot0124.ChordCancellation

def delta (X B : Int) : Int := X-2*B^2
def raw (X B : Int) : Int := 2*X^2+48*X*B^2+24*B^4
def plus (X Y B : Int) : Int := raw X B+16*Y*B
def minus (X Y B : Int) : Int := raw X B-16*Y*B
def twist (X B : Int) : Int := 2*X-12*B^2

theorem chord_numerator (X Y B : Int)
    (h : Y^2=X*(X+2*B^2)*(X+6*B^2)) :
    (Y-8*B^3)^2-(X+10*B^2)*delta X B^2=B^2*minus X Y B := by
  unfold delta minus raw
  have h' : Y^2 = X^3+8*X^2*B^2+12*X*B^4 := by rw [h]; grind
  grind

theorem product_numerators (X Y B : Int)
    (h : Y^2=X*(X+2*B^2)*(X+6*B^2)) :
    plus X Y B * minus X Y B = (delta X B)^2*(twist X B)^2 := by
  unfold plus minus raw delta twist
  have h' := congrArg (fun z : Int => 256*B^2*z) h
  grind

theorem sum_mod_delta (X Y B : Int) :
    plus X Y B + minus X Y B =
      256*B^4 + delta X B*(4*X+104*B^2) := by
  unfold plus minus raw delta
  grind

/-- Outside the fixed coefficient 256 and denominator primes, when
a prime divides the chord denominator it divides exactly one of the
two chord numerators. -/
theorem one_numerator_unit {X Y B p : Int}
    (curve : Y^2=X*(X+2*B^2)*(X+6*B^2))
    (prime : ∀ a b : Int, p∣a*b → p∣a ∨ p∣b)
    (odd : ¬p∣256) (den : ¬p∣B) (h : p∣delta X B) :
    (p∣plus X Y B ∧ ¬p∣minus X Y B) ∨
    (p∣minus X Y B ∧ ¬p∣plus X Y B) := by
  have B4 : ¬p∣B^4 := by
    intro hp
    have hpow : B^4=B*(B*(B*B)) := by grind
    rw [hpow] at hp
    exact den ((((prime _ _ hp).resolve_left den |> prime _ _).resolve_left den |>
      prime _ _).elim id id)
  have notBoth (u : p∣plus X Y B) (v : p∣minus X Y B) : False := by
    have hs := Int.dvd_add u v
    rw [sum_mod_delta] at hs
    have hd : p∣delta X B*(4*X+104*B^2) := Int.dvd_mul_of_dvd_left h
    have hz := Int.dvd_sub hs hd
    have eq0 : 256*B^4+delta X B*(4*X+104*B^2)-delta X B*(4*X+104*B^2)=256*B^4 := by omega
    rw [eq0] at hz
    exact B4 ((prime _ _ hz).resolve_left odd)
  have hp : p∣plus X Y B * minus X Y B := by
    rw [product_numerators X Y B curve, Int.pow_succ]
    skip
    exact Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right h)
  rcases prime _ _ hp with u | v
  · exact Or.inl ⟨u, notBoth u⟩
  · exact Or.inr ⟨v, fun u => notBoth u v⟩

#print axioms chord_numerator
#print axioms product_numerators
#print axioms one_numerator_unit

end StrongRudin.Quartet.Pilot0124.ChordCancellation
