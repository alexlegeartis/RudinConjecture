import StrongRudin.Pilot01211ChordPrimitiveBound

namespace StrongRudin.Quartet.Pilot01211.ChordPrimitiveBound

/-- A product of two primitive homogeneous linear polynomials is
primitive, via an explicit unimodular coordinate change in degree two. -/
theorem primitive_binary_product {p q r s u v w x D : Int}
    (left : u*p+v*q=1) (right : w*r+x*s=1)
    (d0 : D∣p*r) (d1 : D∣p*s+q*r) (d2 : D∣q*s) : D∣1 := by
  have eq0 : u^2*(p*r)+(u*v)*(p*s+q*r)+v^2*(q*s)=u*r+v*s := by
    calc
      _ = (u*p+v*q)*(u*r+v*s) := by grind
      _ = _ := by rw [left,Int.one_mul]
  have eq1 : (-2*u*q)*(p*r)+(u*p-v*q)*(p*s+q*r)+(2*v*p)*(q*s) = -q*r+p*s := by
    calc
      _ = (u*p+v*q)*(-q*r+p*s) := by grind
      _ = _ := by rw [left,Int.one_mul]
  have a : D∣u*r+v*s := eq0 ▸ Int.dvd_add (Int.dvd_add
    (Int.dvd_mul_of_dvd_right d0) (Int.dvd_mul_of_dvd_right d1)) (Int.dvd_mul_of_dvd_right d2)
  have b : D∣ -q*r+p*s := eq1 ▸ Int.dvd_add (Int.dvd_add
    (Int.dvd_mul_of_dvd_right d0) (Int.dvd_mul_of_dvd_right d1)) (Int.dvd_mul_of_dvd_right d2)
  have er : p*(u*r+v*s)-v*(-q*r+p*s)=r := by
    calc
      _ = (u*p+v*q)*r := by grind
      _ = _ := by rw [left,Int.one_mul]
  have es : q*(u*r+v*s)+u*(-q*r+p*s)=s := by
    calc
      _ = (u*p+v*q)*s := by grind
      _ = _ := by rw [left,Int.one_mul]
  have hr : D∣r := er ▸ Int.dvd_sub (Int.dvd_mul_of_dvd_right a) (Int.dvd_mul_of_dvd_right b)
  have hs : D∣s := es ▸ Int.dvd_add (Int.dvd_mul_of_dvd_right a) (Int.dvd_mul_of_dvd_right b)
  exact right ▸ Int.dvd_add (Int.dvd_mul_of_dvd_right hr) (Int.dvd_mul_of_dvd_right hs)

theorem fixed_chord_factor_scale {a b k p q r s : Int} (primitive : a.gcd b=1)
    (top : leading a b = k*p*r) (bot : constant a b = k*q*s) :
    k∣30976 := by
  have d0 : k∣leading a b := ⟨p*r,by rw [top,Int.mul_assoc]⟩
  have d2 : k∣constant a b := ⟨q*s,by rw [bot,Int.mul_assoc]⟩
  have g := Int.dvd_coe_gcd d0 d2
  exact Int.dvd_trans g (fixed_chord_content primitive)

theorem integral_scalar_of_primitive_factors {p q r s u v w x A B C : Int} {k : Rat}
    (h₁ : u*p+v*q=1) (h₂ : w*r+x*s=1)
    (a : (A:Rat)=k*(p*r:Int)) (b : (B:Rat)=k*(p*s+q*r:Int))
    (c : (C:Rat)=k*(q*s:Int)) : ∃ j : Int, k=(j:Rat) := by
  have P : ∃ a b c : Int, a*(p*r)+b*(p*s+q*r)+c*(q*s)=1 := by
    let U := w*p+x*q
    let V := -w*v+x*u
    have U0 : u^2*(p*r)+(u*v)*(p*s+q*r)+v^2*(q*s)=u*r+v*s := by
      calc
        _ = (u*p+v*q)*(u*r+v*s) := by grind
        _ = _ := by rw [h₁,Int.one_mul]
    have V0 : (-2*u*q)*(p*r)+(u*p-v*q)*(p*s+q*r)+(2*v*p)*(q*s) = -q*r+p*s := by
      calc
        _ = (u*p+v*q)*(-q*r+p*s) := by grind
        _ = _ := by rw [h₁,Int.one_mul]
    have E : U*(u*r+v*s)+V*(-q*r+p*s)=1 := by
      unfold U V
      calc
        _ = (u*p+v*q)*(w*r+x*s) := by grind
        _ = _ := by rw [h₁,h₂,Int.one_mul]
    refine ⟨U*u^2+V*(-2*u*q),U*(u*v)+V*(u*p-v*q),U*v^2+V*(2*v*p),?_⟩
    rw [←U0,←V0] at E
    grind
  obtain ⟨i,j,l,h⟩ := P
  have hRat := congrArg (fun t : Int => (t:Rat)) h
  simp only [Rat.intCast_add,Rat.intCast_mul,Rat.intCast_one] at hRat
  refine ⟨i*A+j*B+l*C,?_⟩
  simp only [Rat.intCast_add,Rat.intCast_mul] at a b c ⊢
  rw [a,b,c]
  calc
    k = k*1 := (Rat.mul_one _).symm
    _ = _ := by rw [←hRat]; grind

#print axioms primitive_binary_product
#print axioms fixed_chord_factor_scale
#print axioms integral_scalar_of_primitive_factors
end StrongRudin.Quartet.Pilot01211.ChordPrimitiveBound
