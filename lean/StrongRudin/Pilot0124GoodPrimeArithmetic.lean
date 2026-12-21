import Lean

/-! The two good-prime 0124 checks required by odd torsion reduction.
The reduction/injectivity theorem remains a separate group input. -/
namespace StrongRudin.Quartet.Pilot0124.TorsionReduction

def reduceOrd (p : Nat) : Nat :=
  1 + (List.range p).foldl (fun count x =>
    count + ((List.range p).filter
      (fun y => decide ((y*y)%p = (x*(x+2)*(x+6))%p))).length) 0

/-- The additional point counted here is infinity. -/
theorem good_prime_counts : reduceOrd 5=8 ∧ reduceOrd 7=12 := by
  decide +kernel

/-- The cubic roots are distinct modulo 5 and 7. In characteristic
different from two this is the nonsingularity test on the affine model. -/
theorem good_prime_discriminant :
    (16*2^2*4^2*6^2:Nat)%5≠0 ∧ (16*2^2*4^2*6^2:Nat)%7≠0 := by decide +kernel

/-- If a prime-to-characteristic order injects under those respective
good reductions, an odd torsion order >1 is impossible. -/
theorem odd_order_impossible {r : Nat} (r1 : 1<r) (odd : r%2=1)
    (mod5 : r≠5 → r∣reduceOrd 5) (mod7 : r≠7 → r∣reduceOrd 7) : False := by
  by_cases t : r=5
  · have h := mod7 (by omega)
    rw [good_prime_counts.2,t] at h
    exact (by decide : ¬ ((5:Nat)∣12)) h
  · have h := mod5 t
    rw [good_prime_counts.1] at h
    have bound := Nat.le_of_dvd (by decide : 0<8) h
    have finite : ∀ z : Fin 9, 1<z.val → z.val%2=1 → ¬z.val∣8 := by decide +kernel
    exact finite ⟨r,by omega⟩ r1 odd h

end StrongRudin.Quartet.Pilot0124.TorsionReduction

#print axioms StrongRudin.Quartet.Pilot0124.TorsionReduction.good_prime_counts
#print axioms StrongRudin.Quartet.Pilot0124.TorsionReduction.good_prime_discriminant
#print axioms StrongRudin.Quartet.Pilot0124.TorsionReduction.odd_order_impossible
