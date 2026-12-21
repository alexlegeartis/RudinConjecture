import StrongRudin.ThreeAdicOrder
import StrongRudin.Pilot01211LocalThree

namespace StrongRudin.ThreeAdicOrder

theorem zero_iff_unit {x : Int} {k : Nat} (h : Order x k) : k=0 ↔ x%3 ≠ 0 := by
  constructor
  · rintro rfl
    obtain ⟨u,hu,h⟩ := h
    simpa [h] using hu
  · intro hx
    apply Classical.byContradiction
    intro hk
    obtain ⟨u,hu,h⟩ := h
    have kn : k = (k-1)+1 := by omega
    rw [kn,Int.pow_succ] at h
    have hd : (3:Int) ∣ x := ⟨(3:Int)^(k-1)*u,by grind⟩
    exact hx (Int.emod_eq_zero_of_dvd hd)

theorem mod27_of_ge_three {x : Int} {k : Nat} (h : Order x k) (lo : 3≤k) :
    x%27=0 := by
  obtain ⟨u,_,h⟩ := h
  have kn : k=3+(k-3) := by omega
  rw [kn,Int.pow_add,show (3:Int)^3=27 by decide] at h
  exact Int.emod_eq_zero_of_dvd (show (27:Int)∣x from ⟨(3:Int)^(k-3)*u,by grind⟩)

end StrongRudin.ThreeAdicOrder

namespace StrongRudin.Quartet.Pilot01211.Finite
open StrongRudin.ThreeAdicOrder

/-- Away from the three zero factors, the literal 01211 equation has even
3-orders in all factors. The primitivity input is only the non-simultaneous
divisibility of X and Z by 3. -/
theorem pilotThreeEvenOrders (X Z Y : Int) {a b c : Nat}
    (primitive : Z%3=0 → X%3≠0) (hn : Y≠0)
    (h : Y*Y=X*(X+9*Z^2)*(X+20*Z^2))
    (A : Order X a) (B : Order (X+9*Z^2) b) (C : Order (X+20*Z^2) c) :
    a%2=0 ∧ b%2=0 ∧ c%2=0 := by
  have sum := square_product_even hn A B C h
  have AB : (X+9*Z^2)%3=X%3 := by omega
  by_cases hx : X%3=0
  · have hz : Z%3≠0 := fun h => primitive h hx
    have sZ : (Z^2)%3=1 := by
      rw [Int.pow_succ,Int.pow_one,Int.mul_emod]
      have it : Z%3=1 ∨ Z%3=2 := by omega
      rcases it with it|it <;> rw [it] <;> decide
    have soleC : (X+20*Z^2)%3=2 := by omega
    have C0 : c=0 := (zero_iff_unit C).mpr (by omega)
    have A0 : a≠0 := by intro ea; exact (zero_iff_unit A).mp ea hx
    have B0 : b≠0 := by intro eb; exact (zero_iff_unit B).mp eb (AB.trans hx)
    have A1 : a≠1 := by
      intro e
      rw [e] at A
      obtain ⟨u,hu,hd⟩ := A
      rw [Int.pow_one] at hd
      rw [hd] at h
      exact pilotThreeLiteralPointOrderOneImpossibleCore u Z Y hu hz h
    have B1 : b≠1 := by
      intro e
      rw [e] at B
      obtain ⟨u,hu,hd⟩ := B
      rw [Int.pow_one] at hd
      have ex : X=3*(u-3*Z^2) := by omega
      have hu' : (u-3*Z^2)%3≠0 := by omega
      rw [ex] at h
      exact pilotThreeLiteralPointOrderOneImpossibleCore _ Z Y hu' hz h
    have pair : a=2 ∨ b=2 := by
      apply Classical.byContradiction
      intro no
      have na : a≠2 := fun e => no (Or.inl e)
      have nb : b≠2 := fun e => no (Or.inr e)
      have h₁ := mod27_of_ge_three A (by omega)
      have h₂ := mod27_of_ge_three B (by omega)
      omega
    omega
  · have A0 := (zero_iff_unit A).mpr hx
    have B0 := (zero_iff_unit B).mpr (by rwa [AB])
    omega


private theorem stripEven {x : Int} {k : Nat} (o : Order x k) (e : k%2=0) :
    ∃ u r : Int, u%3≠0 ∧ x=u*(r*r) := by
  obtain ⟨u,hu,h⟩ := o
  refine ⟨u,3^(k/2),hu,?_⟩
  have ek : k=k/2+k/2 := by omega
  calc
    x = (3:Int)^k*u := h
    _ = (3:Int)^(k/2+k/2)*u := by rw [← ek]
    _ = u*((3:Int)^(k/2)*3^(k/2)) := by rw [Int.pow_add]; grind

/-- The 3-part can be stripped as a square from each nonzero projective
factor. This supplies the local square-class input at this prime only. -/
theorem pilotThreeStripSquares (X Z Y : Int)
    (primitive : Z%3=0 → X%3≠0) (hn : Y≠0)
    (h : Y*Y=X*(X+9*Z^2)*(X+20*Z^2)) :
    (∃ u r : Int, u%3≠0 ∧ X=u*(r*r)) ∧
    (∃ u r : Int, u%3≠0 ∧ X+9*Z^2=u*(r*r)) ∧
    (∃ u r : Int, u%3≠0 ∧ X+20*Z^2=u*(r*r)) := by
  have hX : X≠0 := by intro e; rw [e,Int.zero_mul,Int.zero_mul] at h; exact (Int.mul_ne_zero hn hn) h
  have hN : X+9*Z^2≠0 := by intro e; rw [e,Int.mul_zero,Int.zero_mul] at h; exact (Int.mul_ne_zero hn hn) h
  have hB : X+20*Z^2≠0 := by intro e; rw [e,Int.mul_zero] at h; exact (Int.mul_ne_zero hn hn) h
  obtain ⟨a,A⟩ := exists_order hX
  obtain ⟨b,B⟩ := exists_order hN
  obtain ⟨c,C⟩ := exists_order hB
  obtain ⟨ha,hb,hc⟩ := pilotThreeEvenOrders X Z Y primitive hn h A B C
  exact ⟨stripEven A ha,stripEven B hb,stripEven C hc⟩

/-- The three zero endpoints have explicit non-three signed masks. -/
theorem pilotThreeZeroEndpointMasksCore (Z : Int) :
    ((9*Z^2)*(20*Z^2)=5*(6*Z^2)^2 ∧ 9*Z^2=1*(3*Z)^2) ∧
    (-9*Z^2=(-1)*(3*Z)^2 ∧ (-9*Z^2)*(11*Z^2)=(-11)*(3*Z^2)^2) ∧
    (-20*Z^2=(-5)*(2*Z)^2 ∧ -20*Z^2+9*Z^2=(-11)*Z^2) := by
  constructor
  · constructor <;> grind
  · constructor <;> constructor <;> grind

end StrongRudin.Quartet.Pilot01211.Finite
