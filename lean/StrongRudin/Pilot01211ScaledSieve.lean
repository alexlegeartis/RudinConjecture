import StrongRudin.Pilot01211CoreSieve

namespace StrongRudin.Quartet.Pilot01211.ScaledSieve

open ModBridge

def validScaled (m g : Nat) (r : Nat × Nat) : Bool :=
  let (p,c) := r
  let (x,z) := Core.value p m
  decide (0 < p ∧ Nat.gcd (22*g*z) p = 1 ∧
    ((x : Int)-2*z) % p = ((22*g*z*c : Nat):Int) % p)

def checkScaled (m g : Nat) (rs : List (Nat × Nat)) : Bool :=
  rs.all (validScaled m g) &&
    decide (((List.range 193).filter (fun i => rs.all (fun r => Core.accepts r i))).length ≤ 8)

theorem matches_scaled {A D : Int} {m g p r : Nat} (row : validScaled m g (p,r) = true)
    (slope : A*((V m).1-2*(V m).2) = (22*(g:Int)*(V m).2)*D) :
    0 < p ∧ EqM p D (A*r) := by
  simp only [validScaled,decide_eq_true_eq] at row
  let z := (Core.value p m).2
  let x := (Core.value p m).1
  let den := 22*(g:Int)*(V m).2
  have rel := nat_value_eqmod_V p m
  have denrel : EqM p ((22*g*z:Nat):Int) den := by
    simp only [z,Int.natCast_mul,den]
    exact em (rfl : EqM (p:Int) (((22:Nat):Int)*(g:Int)) (22*(g:Int))) rel.2
  have rhsrel : EqM p ((22*g*z*r:Nat):Int) (den*r) := by
    rw [Int.natCast_mul]
    exact em denrel rfl
  have lhsrel : EqM p ((x:Int)-2*z) ((V m).1-2*(V m).2) := by
    exact es rel.1 (em (rfl : EqM (p:Int) 2 2) rel.2)
  have h : EqM p ((V m).1-2*(V m).2) (den*r) :=
    lhsrel.symm.trans (row.2.2.trans rhsrel)
  refine ⟨row.1,?_⟩
  have hh : EqM p (den*D) (den*(A*r)) := by
    rw [← show A*((V m).1-2*(V m).2) = den*D from slope]
    have mul := em (rfl : EqM (p:Int) A A) h
    rwa [show A*(den*r)=den*(A*r) by grind] at mul
  have hz : 0≤(V m).2 := (V_nonneg m).2
  have e : (22*g*z)%p=(22*g*(V m).2.natAbs)%p := by
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,Int.natCast_emod,Int.natCast_mul,Int.natCast_mul,
      Int.natCast_mul,Int.natCast_mul,Int.natAbs_of_nonneg hz]
    exact denrel
  have gp : Nat.gcd (22*g*(V m).2.natAbs) p=1 := by
    have H := row.2.1
    change Nat.gcd (22*g*z) p=1 at H
    rw [Nat.gcd_comm,Nat.gcd_rec p _,← e,← Nat.gcd_rec p _,Nat.gcd_comm]
    exact H
  have hg : Int.gcd den (p:Int) = 1 := by
    rw [Int.gcd_eq_natAbs_gcd_natAbs]
    simpa only [den,Int.natAbs_mul,Int.natAbs_natCast,show Int.natAbs (22:Int)=22 from rfl] using gp
  have hdv : (p:Int) ∣ den*(D-A*r) := by
    rw [Int.mul_sub]
    exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hh)
  have d : (p:Int) ∣ D-A*r := by
    have h' := (Int.dvd_gcd_mul_iff_dvd_mul (k := (p:Int)) (n := den)
      (m := D-A*r)).2 hdv
    rwa [Int.gcd_comm (p:Int) den,hg,Int.ofNat_one,Int.one_mul] at h'
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd d)

theorem scaled_row_bounds_hits {A D x u v : Int} {m g : Nat}
    {rs : List (Nat × Nat)} (cert : checkScaled m g rs = true)
    (slope : A*((V m).1-2*(V m).2) = (22*(g:Int)*(V m).2)*D)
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
    obtain ⟨hp,h⟩ := matches_scaled (List.all_eq_true.mp tests _ hit) slope
    exact accepts_of_match hp h bez ax hy
  exact Nat.le_trans (nd.length_le_of_subset incl) small'

end StrongRudin.Quartet.Pilot01211.ScaledSieve
