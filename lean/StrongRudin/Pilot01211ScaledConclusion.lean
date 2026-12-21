import StrongRudin.Pilot01211ScaledRows

namespace StrongRudin.Quartet.Pilot01211.ScaledSieve
open ModBridge

/-- Every admissible dilation in the 97-term window satisfies the
verified modular bound, in either physical orientation. The curve is
used only through the stated integer slope equation. -/
theorem excludes_scaled_odd_pilot_multipliers {a q e x u v : Int} {j m g : Nat}
    (hj : j ≤ 96) (sign : e=1 ∨ e= -1)
    (lo : 5 ≤ m) (hi : m ≤ 69) (odd : m%2=1) (hg : 0<g) (gmax : g≤8)
    (slope : (a+q*(j:Int))*((V m).1-2*(V m).2) = (22*(g:Int)*(V m).2)*(e*q))
    (bez : u*(a+q*(j:Int))+v*(e*q)=1) (anchor : x^2=a+q*(j:Int))
    {xs : List Nat} (nd : xs.Nodup)
    (actual : ∀ i ∈ xs, i ≤ 96 ∧ ∃ y : Int, y^2=a+q*(i:Int)) :
    xs.length ≤ 8 := by
  have cert := all_small_checks lo hi odd hg gmax
  let offset (k : Nat) : Int := e*((k:Int)-j)+96
  let index (k : Nat) := (offset k).toNat
  have bound (k : Nat) (hk : k≤96) : 0≤offset k ∧ offset k≤192 := by
    rcases sign with rfl | rfl <;> dsimp [offset] <;> omega
  have cast (k : Nat) (hk : k≤96) : (index k:Int)=offset k :=
    Int.toNat_of_nonneg (bound k hk).1
  have distinct : (xs.map index).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp_of_mem _ nd
    intro i k hi hk different same
    apply different
    have eq : offset i=offset k := by rw [← cast i (actual i hi).1, ← cast k (actual k hk).1, same]
    rcases sign with rfl | rfl <;> dsimp [offset] at eq <;> omega
  have cap := scaled_row_bounds_hits cert slope bez anchor distinct (by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hky,y,hy⟩ := actual k hk
    refine ⟨by have := (bound k hky).2; rw [←cast k hky] at this; omega, y,?_⟩
    rw [hy,cast k hky]
    rcases sign with rfl | rfl <;> dsimp [offset] <;> grind)
  simpa using cap


end StrongRudin.Quartet.Pilot01211.ScaledSieve

#print axioms StrongRudin.Quartet.Pilot01211.ScaledSieve.excludes_scaled_odd_pilot_multipliers
