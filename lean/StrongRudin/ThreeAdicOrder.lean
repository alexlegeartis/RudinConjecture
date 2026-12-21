import Lean

namespace StrongRudin.ThreeAdicOrder

def Order (x : Int) (k : Nat) : Prop := ∃ u : Int, u%3 ≠ 0 ∧ x=(3:Int)^k*u

theorem exists_order {x : Int} (hx : x ≠ 0) : ∃ k, Order x k := by
  let P (m : Nat) := ∀ y : Int, y.natAbs = m → y ≠ 0 → ∃ k, Order y k
  have all (m : Nat) : P m := Nat.strongRecOn m (motive:=P) (by
    intro n ih y hy hn
    by_cases hmod : y%3=0
    · have hd := Int.dvd_iff_emod_eq_zero.mpr hmod
      have he := Int.ediv_mul_cancel hd
      have zn : y/3 ≠ 0 := by
        intro h
        rw [h,Int.zero_mul] at he
        exact hn he.symm
      have hl : (y/3).natAbs<n := by
        have e := congrArg Int.natAbs he
        rw [Int.natAbs_mul,hy] at e
        have hp := Int.natAbs_pos.mpr zn
        change (y/3).natAbs * 3 = n at e
        omega
      obtain ⟨k,u,hu,hk⟩ := ih _ hl _ rfl zn
      refine ⟨k+1,u,hu,?_⟩
      rw [← he,hk,Int.pow_succ]
      grind
    · exact ⟨0,y,hmod,by simp⟩)
  exact all _ x rfl hx

private theorem eq_exponent {m n : Nat} {u v : Int} (hu : u%3 ≠ 0) (hv : v%3 ≠ 0)
    (h : (3:Int)^m*u=(3:Int)^n*v) : m=n := by
  induction m generalizing n with
  | zero =>
      cases n with
      | zero => rfl
      | succ n =>
          rw [Int.pow_zero,Int.one_mul,Int.pow_succ] at h
          have hd : (3:Int)∣u := ⟨(3:Int)^n*v,by grind⟩
          exact False.elim (hu (Int.emod_eq_zero_of_dvd hd))
  | succ m ih =>
      cases n with
      | zero =>
          rw [Int.pow_zero,Int.one_mul,Int.pow_succ] at h
          have hd : (3:Int)∣v := ⟨(3:Int)^m*u,by grind⟩
          exact False.elim (hv (Int.emod_eq_zero_of_dvd hd))
      | succ n =>
          rw [Int.pow_succ,Int.pow_succ] at h
          have e : (3:Int)*(3^m*u) = 3*(3^n*v) := by grind
          exact congrArg Nat.succ (ih (Int.eq_of_mul_eq_mul_left (by decide) e))

theorem unique {x : Int} {m n : Nat} (hm : Order x m) (hn : Order x n) : m=n := by
  obtain ⟨u,hu,h⟩ := hm
  obtain ⟨v,hv,e⟩ := hn
  exact eq_exponent hu hv (h.symm.trans e)

theorem unit_mul {u v : Int} (hu : u%3 ≠ 0) (hv : v%3 ≠ 0) : (u*v)%3 ≠ 0 := by
  have e : u%3=1 ∨ u%3=2 := by omega
  have f : v%3=1 ∨ v%3=2 := by omega
  rw [Int.mul_emod]
  rcases e with e|e <;> rcases f with f|f <;> rw [e,f] <;> decide

theorem mul_order {x y : Int} {m n : Nat} (hx : Order x m) (hy : Order y n) :
    Order (x*y) (m+n) := by
  obtain ⟨u,hu,h⟩ := hx
  obtain ⟨v,hv,e⟩ := hy
  refine ⟨u*v,unit_mul hu hv,?_⟩
  rw [h,e,Int.pow_add]
  grind

theorem square_product_even {x y z w : Int} {a b c : Nat} (hw : w ≠ 0)
    (ha : Order x a) (hb : Order y b) (hc : Order z c)
    (he : w*w=x*y*z) : (a+b+c)%2=0 := by
  obtain ⟨m,hm⟩ := exists_order hw
  have same : m+m=a+b+c := unique ((mul_order hm hm)) (he.symm ▸ mul_order (mul_order ha hb) hc)
  omega

end StrongRudin.ThreeAdicOrder
