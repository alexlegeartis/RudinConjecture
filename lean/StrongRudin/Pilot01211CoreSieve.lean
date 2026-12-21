import StrongRudin.PilotModBridge

namespace StrongRudin.Quartet.Pilot01211.ModBridge

/-- Cancel the exact recurrence denominator in the tested modulus
without introducing a field or requiring the modulus to be prime. -/
theorem matches_of_core_test {A D : Int} {m p r : Nat}
    (row : Core.valid m (p,r) = true)
    (slope : A*((V m).1-2*(V m).2) = (22*(V m).2)*D) :
    0 < p ∧ EqM p D (A*r) := by
  obtain ⟨hp,_,h⟩ := checked_test_unreduced m p r row
  refine ⟨hp, ?_⟩
  let den := 22*(V m).2
  have hh : EqM p (den*D) (den*(A*r)) := by
    rw [← show A*((V m).1-2*(V m).2) = den*D from slope]
    have h1 := em (rfl : EqM (p:Int) A A) h
    rw [show den*(A*r) = A*(22*(V m).2*r) by dsimp [den]; grind]
    exact h1
  have hg : Int.gcd den (p:Int) = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs]
    simp only [den, Int.natAbs_mul, Int.natAbs_natCast]
    exact test_denominator_coprime m p r row
  have hdv : (p:Int) ∣ den*(D-A*r) := by
    rw [Int.mul_sub]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hh)
  have d : (p:Int) ∣ D-A*r := by
    have h' := (Int.dvd_gcd_mul_iff_dvd_mul (k := (p:Int)) (n := den)
      (m := D-A*r)).2 hdv
    rwa [Int.gcd_comm (p:Int) den, hg, Int.ofNat_one, Int.one_mul] at h'
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd d)

private theorem reference_has (p n z : Nat) (hz : z < n) :
    (referenceSquareMask p n).testBit (z^2 % p) = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [referenceSquareMask, Nat.testBit_or]
    by_cases e : z = n
    · simp [e]
    · simp [ih (by omega)]

/-- Integers at signed offset `i-96` that really are square hits
survive the literal mask used to certify the pilot rows. -/
theorem accepts_of_match {A D x y u v : Int} {p r i : Nat}
    (hp : 0 < p) (h : EqM p D (A*r))
    (bez : u*A+v*D=1) (ax : x^2=A)
    (hy : y^2=A+D*((i:Int)-96)) :
    Core.accepts (p,r) i = true := by
  let w := (i:Int)-96
  let c := u+v*(r:Int)
  let z := c*x*y
  have hv : EqM p (c*A) 1 := by
    have b := ea (rfl : EqM (p:Int) (u*A) (u*A)) (em (rfl : EqM (p:Int) v v) h.symm)
    rw [bez] at b
    rw [show c*A = u*A+v*(A*r) by dsimp [c]; grind]
    exact b
  have hy' : EqM p (y^2) (A*(1+r*w)) := by
    rw [hy]
    rw [show A*(1+r*w) = A+(A*r)*w by grind]
    exact ea (rfl : EqM (p:Int) A A) (em h (rfl : EqM (p:Int) w w))
  have hz : EqM p (z^2) (1+r*w) := by
    unfold EqM
    calc
      z^2 % (p:Int) = (c^2*A*y^2) % (p:Int) := by congr 1; dsimp [z]; rw [← ax]; grind
      _ = (c^2*A*(A*(1+r*w))) % (p:Int) := em (rfl : EqM (p:Int) (c^2*A) (c^2*A)) hy'
      _ = ((c*A)^2*(1+r*w)) % (p:Int) := by congr 1; grind
      _ = _ := by
        simpa [EqM] using (em (ep hv 2) (rfl : EqM (p:Int) (1+r*w) (1+r*w)))
  have hpos : (0:Int)<p := by omega
  have hn := Int.emod_nonneg z (by omega : (p:Int) ≠ 0)
  have hb := Int.emod_lt_of_pos z hpos
  let j := (z%(p:Int)).toNat
  have hj : j < p := by dsimp [j]; omega
  have hcast : (j:Int) = z%(p:Int) := Int.toNat_of_nonneg hn
  have eq : j^2 % p = ((1+r*w) % (p:Int)).toNat := by
    have J : EqM p (j:Int) z := by
      unfold EqM
      rw [hcast,Int.emod_emod]
    have K := (ep J 2).trans hz
    unfold EqM at K
    have E : (((j^2%p:Nat):Int)) = (1+r*w)%(p:Int) := by
      rw [Int.natCast_emod,Int.natCast_pow,K]
    exact (congrArg Int.toNat E)
  change (Core.mask p).testBit (((1+r*w) % (p:Int)).toNat) = true
  rw [squareMask_compatible,← eq]
  exact reference_has p p j hj

/-- The checked row directly excludes nine distinct signed offsets
from the real hit pattern under the single exact integer slope equation.
No ZMod or Finset comparison is needed for the literal list count. -/
theorem checked_row_bounds_hits {A D x u v : Int} {m : Nat}
    {rs : List (Nat × Nat)} (cert : Core.check m rs = true)
    (slope : A*((V m).1-2*(V m).2) = (22*(V m).2)*D)
    (bez : u*A+v*D=1) (ax : x^2=A)
    {xs : List Nat} (nd : xs.Nodup)
    (actual : ∀ i ∈ xs, i < 193 ∧ ∃ y : Int, y^2 = A+D*((i:Int)-96)) :
    xs.length ≤ 8 := by
  obtain ⟨tests,small⟩ := Bool.and_eq_true_iff.mp cert
  have small' := of_decide_eq_true small
  have incl : xs ⊆ (List.range 193).filter (fun i => rs.all (fun r => Core.accepts r i)) := by
    intro i hi
    obtain ⟨range,y,hy⟩ := actual i hi
    apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr range,List.all_eq_true.mpr ?_⟩
    rintro ⟨p,r⟩ hit
    obtain ⟨hp,h⟩ := matches_of_core_test (List.all_eq_true.mp tests _ hit) slope
    exact accepts_of_match hp h bez ax hy
  exact Nat.le_trans (nd.length_le_of_subset incl) small'

end StrongRudin.Quartet.Pilot01211.ModBridge

namespace StrongRudin.Quartet.Pilot01211.ModBridge

set_option maxRecDepth 10000 in
theorem checked_odd_multipliers {m : Nat} (lo : 23 ≤ m) (hi : m ≤ 69) (odd : m%2=1) :
    ∃ rs : List (Nat × Nat), Core.check m rs = true := by
  have roster : Core.rows.map Prod.fst = (List.range 24).map (fun i => 23+2*i) := by
    decide +kernel
  have h : m ∈ Core.rows.map Prod.fst := by
    rw [roster]
    exact List.mem_map.mpr ⟨(m-23)/2,List.mem_range.mpr (by omega),by omega⟩
  obtain ⟨row,hr,rfl⟩ := List.mem_map.mp h
  exact ⟨row.2,List.all_eq_true.mp Core.rows_checked row hr⟩

/-- In either physical orientation the 24 checked rows leave at most
eight hits in a 97-term progression, given the unreduced slope
equation for this multiple. No signed offset is silently dropped. -/
theorem excludes_odd_pilot_multipliers {a q e x u v : Int} {j m : Nat}
    (hj : j ≤ 96) (sign : e=1 ∨ e= -1)
    (lo : 23 ≤ m) (hi : m ≤ 69) (odd : m%2=1)
    (slope : (a+q*(j:Int))*((V m).1-2*(V m).2) = (22*(V m).2)*(e*q))
    (bez : u*(a+q*(j:Int))+v*(e*q)=1) (anchor : x^2=a+q*(j:Int))
    {xs : List Nat} (nd : xs.Nodup)
    (actual : ∀ i ∈ xs, i ≤ 96 ∧ ∃ y : Int, y^2=a+q*(i:Int)) :
    xs.length ≤ 8 := by
  obtain ⟨rs,cert⟩ := checked_odd_multipliers lo hi odd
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
  have cap := checked_row_bounds_hits cert slope bez anchor distinct (by
    intro i hi
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hi
    obtain ⟨hky,y,hy⟩ := actual k hk
    refine ⟨by have := (bound k hky).2; rw [←cast k hky] at this; omega, y,?_⟩
    rw [hy,cast k hky]
    rcases sign with rfl | rfl <;> dsimp [offset] <;> grind)
  simpa using cap

end StrongRudin.Quartet.Pilot01211.ModBridge

#print axioms StrongRudin.Quartet.Pilot01211.ModBridge.matches_of_core_test
#print axioms StrongRudin.Quartet.Pilot01211.ModBridge.accepts_of_match
#print axioms StrongRudin.Quartet.Pilot01211.ModBridge.checked_row_bounds_hits
#print axioms StrongRudin.Quartet.Pilot01211.ModBridge.excludes_odd_pilot_multipliers
