import Lean

namespace StrongRudin.Quartet.Pilot01211.Finite

private theorem sq_unit_five (z : Int) (h : z%5 ≠ 0) : (z*z)%5 ≠ 0 := by
  have v : z%5=1 ∨ z%5=2 ∨ z%5=3 ∨ z%5=4 := by omega
  rw [Int.mul_emod]
  rcases v with e|e|e|e <;> rw [e] <;> decide

private theorem sq_unit_eleven (z : Int) (h : z%11 ≠ 0) : (z*z)%11 ≠ 0 := by
  have v : z%11=1 ∨ z%11=2 ∨ z%11=3 ∨ z%11=4 ∨ z%11=5 ∨
      z%11=6 ∨ z%11=7 ∨ z%11=8 ∨ z%11=9 ∨ z%11=10 := by omega
  rw [Int.mul_emod]
  rcases v with e|e|e|e|e|e|e|e|e|e <;> rw [e] <;> decide

/-- At 5, the only coincident pair is the first and third factors.
When both vanish modulo 5, their common order is exactly one in the
sense that at least one does not vanish modulo 25. -/
theorem pilotFiveCollision (X Z : Int) (primitive : Z%5=0 → X%5≠0) :
    (X%5=0 ↔ (X+20*(Z*Z))%5=0) ∧
    (X%5=0 → (X+9*(Z*Z))%5≠0 ∧
      (X%25≠0 ∨ (X+20*(Z*Z))%25≠0)) := by
  constructor
  · omega
  · intro x0
    have hz : Z%5≠0 := fun k => primitive k x0
    have us := sq_unit_five Z hz
    constructor <;> omega

/-- At 11, the only coincident pair is the shifted pair. In its
collision case at least one of these factors has exact order one. -/
theorem pilotElevenCollision (X Z : Int) (primitive : Z%11=0 → X%11≠0) :
    ((X+9*(Z*Z))%11=0 ↔ (X+20*(Z*Z))%11=0) ∧
    ((X+9*(Z*Z))%11=0 → X%11≠0 ∧
      ((X+9*(Z*Z))%121≠0 ∨ (X+20*(Z*Z))%121≠0)) := by
  constructor
  · omega
  · intro b0
    have hz : Z%11≠0 := by
      intro gz
      have z0 : (Z*Z)%11=0 := by rw [Int.mul_emod,gz]; decide
      exact primitive gz (by omega)
    have us := sq_unit_eleven Z hz
    constructor <;> omega

end StrongRudin.Quartet.Pilot01211.Finite

#print axioms StrongRudin.Quartet.Pilot01211.Finite.pilotFiveCollision
#print axioms StrongRudin.Quartet.Pilot01211.Finite.pilotElevenCollision

namespace StrongRudin.Quartet.Pilot01211.Finite
private theorem m5 {a b c d : Int} (h : a%5=b%5) (g : c%5=d%5) :
    (a*c)%5=(b*d)%5 := by
  calc
    _ = (a%5*(c%5))%5 := Int.mul_emod _ _ _
    _ = _ := by rw [h,g,← Int.mul_emod]
private theorem a5 {a b c d : Int} (h : a%5=b%5) (g : c%5=d%5) :
    (a+c)%5=(b+d)%5 := by
  calc
    _ = (a%5+c%5)%5 := Int.add_emod _ _ _
    _ = _ := by rw [h,g,← Int.add_emod]

private def I (n : Fin 5) : Int := n.val

/-- When both colliding factors have 5-order exactly one, the divided
first factor is forced into a single residue relative to the denominator. -/
theorem pilotFiveUnitPair (u Z v : Int) (hz : Z%5 ≠ 0) (hu : u%5≠0)
    (hc : (u+4*(Z*Z))%5≠0)
    (h : v*v = u*(5*u+9*(Z*Z))*(u+4*(Z*Z))) :
    u%5=(3*(Z*Z))%5 := by
  have H : ∀ U S V : Fin 5, I S≠0 → I U≠0 →
      (I U+4*(I S*I S))%5≠0 →
      (I V*I V)%5=(I U*(5*I U+9*(I S*I S))*(I U+4*(I S*I S)))%5 →
      I U=(3*(I S*I S))%5 := by decide +kernel
  let U : Fin 5 := ⟨(u%5).toNat, by omega⟩
  let S : Fin 5 := ⟨(Z%5).toNat, by omega⟩
  let V : Fin 5 := ⟨(v%5).toNat, by omega⟩
  have ue : I U=u%5 := Int.toNat_of_nonneg (by omega)
  have ze : I S=Z%5 := Int.toNat_of_nonneg (by omega)
  have ve : I V=v%5 := Int.toNat_of_nonneg (by omega)
  have um : (I U)%5=u%5 := by rw [ue,Int.emod_emod]
  have zm : (I S)%5=Z%5 := by rw [ze,Int.emod_emod]
  have vm : (I V)%5=v%5 := by rw [ve,Int.emod_emod]
  have sz := m5 zm zm
  have b₀ := a5 (m5 (rfl : (5:Int)%5=5%5) um)
      (m5 (rfl : (9:Int)%5=9%5) sz)
  have c₀ := a5 um (m5 (rfl : (4:Int)%5=4%5) sz)
  have eq := (m5 vm vm).trans ((congrArg (fun q : Int => q%5) h).trans (m5 (m5 um b₀) c₀).symm)
  have r := H U S V (by omega) (by omega) (by rwa [c₀]) eq
  exact ue.symm.trans (r.trans (m5 (rfl : (3:Int)%5=3%5) sz))

end StrongRudin.Quartet.Pilot01211.Finite

#print axioms StrongRudin.Quartet.Pilot01211.Finite.pilotFiveUnitPair

namespace StrongRudin.Quartet.Pilot01211.Finite

/-- The residue constraint applies directly to the original integral
quartet equation on the order-one branch. -/
theorem pilotFiveOriginalUnitPair (X Z Y u : Int)
    (primitive : Z%5=0 → X%5≠0) (hx : X=5*u) (ha : X%25≠0)
    (hb : (X+20*(Z*Z))%25≠0)
    (h : Y*Y=X*(X+9*(Z*Z))*(X+20*(Z*Z))) :
    u%5=(3*(Z*Z))%5 := by
  have x0 : X%5=0 := by omega
  have z0 : Z%5≠0 := fun z => primitive z x0
  have hu : u%5≠0 := by omega
  have hc : (u+4*(Z*Z))%5≠0 := by omega
  have y0 : Y%5=0 := by
    apply Classical.byContradiction
    intro hy
    have z := sq_unit_five Y hy
    rw [h] at z
    have d : (X*(X+9*(Z*Z))*(X+20*(Z*Z)))%5=0 := by
      calc
        _ = ((X*(X+9*(Z*Z)))%5*((X+20*(Z*Z))%5))%5 := Int.mul_emod _ _ _
        _ = 0 := by rw [Int.mul_emod X, x0]; simp
    exact z d
  let v := Y/5
  have hv : Y=5*v := by dsimp [v]; omega
  have hn : (25:Int)*(v*v)=25*(u*(5*u+9*(Z*Z))*(u+4*(Z*Z))) := by
    rw [hv,hx] at h
    grind
  exact pilotFiveUnitPair u Z v z0 hu hc (Int.eq_of_mul_eq_mul_left (by decide) hn)

end StrongRudin.Quartet.Pilot01211.Finite

#print axioms StrongRudin.Quartet.Pilot01211.Finite.pilotFiveOriginalUnitPair
