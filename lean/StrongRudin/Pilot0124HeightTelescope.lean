import Lean
import StrongRudin.Pilot0124HeightCap
import StrongRudin.Pilot0124DuplicationSize

namespace StrongRudin.Quartet.Pilot0124.HeightTelescope

/-- An exact integer telescoping bound. The signed offsets avoid all
rounding assumptions and also allow heights smaller than an error. -/
theorem telescope (h : Nat → Int) (a b : Int)
    (step : ∀ n, 4*h n≤h (n+1)+a ∧ h (n+1)≤4*h n+b) :
    ∀ n, 4^n*(3*h 0-a)≤3*h n-a ∧
      3*h n+b≤4^n*(3*h 0+b) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    have sl : 4*(3*h n-a)≤3*h (n+1)-a := by have := (step n).1; omega
    have su : 3*h (n+1)+b≤4*(3*h n+b) := by have := (step n).2; omega
    have l := Int.le_trans (Int.mul_le_mul_of_nonneg_left ih.1 (by decide : (0:Int)≤4)) sl
    have u := Int.le_trans su (Int.mul_le_mul_of_nonneg_left ih.2 (by decide : (0:Int)≤4))
    rw [Int.pow_succ]
    constructor
    · simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using l
    · simpa only [Int.mul_assoc,Int.mul_comm,Int.mul_left_comm] using u

/-- Shift the already checked duplication error to the third double,
without paying its accumulated error again. -/
theorem shifted_bounds {h : Nat → Int}
    (step : ∀ n, 4*h n≤h (n+1)+22 ∧ h (n+1)≤4*h n+11) :
    ∀ k n : Nat,
      (4:Int)^n*(3*h k-22) + 22 ≤ 3*h (k+n) ∧
      3*h (k+n) + 11 ≤ (4:Int)^n*(3*h k+11) := by
  intro k n
  let r := fun i => h (k+i)
  have mr (i : Nat) : 4*r i ≤ r (i+1)+22 ∧ r (i+1)≤4*r i+11 := by
    unfold r
    rw [←Nat.add_assoc]
    exact step (k+i)
  have t := telescope r 22 11 mr n
  dsimp [r] at t
  omega

theorem eight_seed_lower {h : Nat → Int} (seed : h 3=60)
    (step : ∀ n, 4*h n≤h (n+1)+22 ∧ h (n+1)≤4*h n+11) :
    ∀ n : Nat, (4:Int)^n*158+22 ≤ 3*h (3+n) := by
  intro n
  have t := (shifted_bounds step 3 n).1
  simpa only [seed,show (3:Int)*60-22=158 by decide] using t

end StrongRudin.Quartet.Pilot0124.HeightTelescope

#print axioms StrongRudin.Quartet.Pilot0124.HeightTelescope.telescope
#print axioms StrongRudin.Quartet.Pilot0124.HeightTelescope.shifted_bounds
#print axioms StrongRudin.Quartet.Pilot0124.HeightTelescope.eight_seed_lower

namespace StrongRudin.Quartet.Pilot0124.HeightTelescope

private theorem natBezout : ∀ n a : Nat,
    ∃ b c : Int, b*(a:Int)+c*(n:Int)=(Nat.gcd a n:Int) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n recurse =>
      intro a
      by_cases h : n=0
      · subst n
        exact ⟨1,0,by simp⟩
      · have hn : 0<n := by omega
        obtain ⟨b,c,H⟩ := recurse (a%n) (Nat.mod_lt a hn) n
        refine ⟨c,b-c*(a/n:Nat),?_⟩
        have E := congrArg (fun u : Nat => (u:Int)) (Nat.mod_add_div a n)
        simp only [Int.natCast_add,Int.natCast_mul] at E
        rw [Nat.gcd_comm a n,Nat.gcd_rec n a,Nat.gcd_comm (a%n) n,← H]
        grind

private theorem signed_primitive (x z : Int) (g : Int.gcd x z=1) :
    ∃ u v : Int, u*x+v*z=1 := by
  obtain ⟨a,b,h⟩ := natBezout z.natAbs x.natAbs
  rw [←Int.gcd_eq_natAbs_gcd_natAbs,g] at h
  have e1 := Int.natAbs_eq x
  have e2 := Int.natAbs_eq z
  rcases e1 with e1|e1 <;> rcases e2 with e2|e2
  · exact ⟨a,b,by rw [e1,e2]; exact h⟩
  · exact ⟨a,-b,by rw [e1,e2]; grind⟩
  · exact ⟨-a,b,by rw [e1,e2]; grind⟩
  · exact ⟨-a,-b,by rw [e1,e2]; grind⟩

private theorem reduction_primitive (x z : Int) (hn : x≠0 ∨ z≠0) :
    Int.gcd (HeightCap.reduce (x,z)).1 (HeightCap.reduce (x,z)).2=1 := by
  let g := Int.gcd x z
  unfold HeightCap.reduce
  change Int.gcd (x/(g:Int)) (z/(g:Int))=1
  rw [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_ediv_of_dvd (Int.gcd_dvd_left x z),
    Int.natAbs_ediv_of_dvd (Int.gcd_dvd_right x z)]
  simp only [Int.natAbs_natCast]
  change Nat.gcd (x.natAbs/(x.natAbs.gcd z.natAbs)) (z.natAbs/(x.natAbs.gcd z.natAbs))=1
  rcases hn with h|h
  · exact Nat.gcd_div_gcd_div_gcd_of_pos_left (Int.natAbs_pos.mpr h)
  · exact Nat.gcd_div_gcd_div_gcd_of_pos_right (Int.natAbs_pos.mpr h)

theorem double_primitive (x z : Int) (g : Int.gcd x z=1) :
    Int.gcd (HeightCap.double (x,z)).1 (HeightCap.double (x,z)).2=1 := by
  change Int.gcd (HeightCap.reduce (DuplicationGcd.top x z,DuplicationGcd.bot x z)).1
    (HeightCap.reduce (DuplicationGcd.top x z,DuplicationGcd.bot x z)).2=1
  apply reduction_primitive
  by_cases t : DuplicationGcd.top x z = 0
  · right
    intro b
    have h := (DuplicationGcd.duplication_raw_size x z).1
    have both : x=0 ∧ z=0 := by simpa [t,b] using h
    simp [both.1,both.2] at g
  · exact Or.inl t

theorem double_bit_error (x z : Int) (g : Int.gcd x z=1) :
    let h := (HeightCap.bitFloor (x,z):Int)
    let h' := (HeightCap.bitFloor (HeightCap.double (x,z)):Int)
    4*h≤h'+22 ∧ h'≤4*h+11 := by
  obtain ⟨u,v,bez⟩ := signed_primitive x z g
  have bound := DuplicationGcd.duplication_bit_error bez
  change 4*(HeightCap.bitFloor (x,z):Int)≤
       (HeightCap.bitFloor (HeightCap.double (x,z)):Int)+22 ∧
       (HeightCap.bitFloor (HeightCap.double (x,z)):Int)≤
       4*(HeightCap.bitFloor (x,z):Int)+11
  change 4*(HeightCap.bitFloor (x,z))≤
     HeightCap.bitFloor (HeightCap.double (x,z))+22 ∧
     HeightCap.bitFloor (HeightCap.double (x,z))≤4*(HeightCap.bitFloor (x,z))+11 at bound
  omega

end StrongRudin.Quartet.Pilot0124.HeightTelescope

#print axioms StrongRudin.Quartet.Pilot0124.HeightTelescope.double_primitive
#print axioms StrongRudin.Quartet.Pilot0124.HeightTelescope.double_bit_error

namespace StrongRudin.Quartet.Pilot0124.HeightTelescope

def orbit (P : Int × Int) : Nat → Int × Int
  | 0 => P
  | n+1 => HeightCap.double (orbit P n)

theorem orbit_primitive {P : Int × Int} (g : Int.gcd P.1 P.2=1) (n : Nat) :
    Int.gcd (orbit P n).1 (orbit P n).2=1 := by
  induction n with
  | zero => exact g
  | succ n ih =>
    exact double_primitive (orbit P n).1 (orbit P n).2 ih

theorem orbit_step {P : Int × Int} (g : Int.gcd P.1 P.2=1) (n : Nat) :
    let h := (HeightCap.bitFloor (orbit P n):Int)
    let h' := (HeightCap.bitFloor (orbit P (n+1)):Int)
    4*h≤h'+22 ∧ h'≤4*h+11 :=
  double_bit_error (orbit P n).1 (orbit P n).2 (orbit_primitive g n)

theorem tangent_eight_growth (n : Nat) :
    (4:Int)^n*158+22≤3*(HeightCap.bitFloor (orbit (2,1) (3+n)):Int) := by
  apply eight_seed_lower (h := fun i => (HeightCap.bitFloor (orbit (2,1) i):Int))
  · have h := HeightCap.height_floor_eight
    change HeightCap.bitFloor (orbit (2,1) 3)=60 at h
    exact_mod_cast h
  · exact orbit_step (P:=(2,1)) (by decide)

end StrongRudin.Quartet.Pilot0124.HeightTelescope

#print axioms StrongRudin.Quartet.Pilot0124.HeightTelescope.orbit_primitive
#print axioms StrongRudin.Quartet.Pilot0124.HeightTelescope.tangent_eight_growth
