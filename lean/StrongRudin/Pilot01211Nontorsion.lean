import StrongRudin.Pilot01211SecantSaturation

/-! For the actual pilot T=(2,22) on y²=x(x+9)(x+20), the
denominator of x(4T) has a nonzero dyadic exponent. Every further
doubling increases that exponent by exactly two. No finite-field
point count, reduction-injectivity theorem or torsion assumption
is used. The group-to-coordinate identification is a separate input. -/
namespace StrongRudin.Quartet.Pilot01211.Nontorsion

open SecantSaturation

def F (x z : Nat) : Nat := ((x:Int)^2-180*(z:Int)^2).natAbs^2
def G (x z : Nat) : Nat := 4*x*z*(x+9*z)*(x+20*z)

def ExactDyadic (k n : Nat) : Prop := ∃ r : Nat, r%2=1 ∧ n=2^k*r

private theorem odd_mul {u v : Nat} (hu : u%2=1) (hv : v%2=1) : (u*v)%2=1 := by
  rw [Nat.mul_mod,hu,hv]

private theorem two_coprime_of_odd {m : Nat} (hm : m%2=1) : Nat.Coprime 2 m := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,hm]
  decide

private theorem num_odd_of_den_even {x z : Nat} (co : Nat.Coprime x z)
    (hz : z%2=0) : x%2=1 := by
  by_cases h : x%2=0
  · have eq := Nat.gcd_eq_one_iff.mp co.gcd_eq_one 2
      (Nat.dvd_of_mod_eq_zero h) (Nat.dvd_of_mod_eq_zero hz)
    omega
  · omega

private theorem F_odd {x z : Nat} (hx : x%2=1) : F x z % 2=1 := by
  let T : Int := (x:Int)^2-180*(z:Int)^2
  have xe : (x:Int)=2*((x/2:Nat):Int)+1 := by omega
  have xs : (x:Int)^2=4*((x/2:Nat):Int)*(((x/2:Nat):Int)+1)+1 := by
    rw [show ((x:Int)^2) = (2*((x/2:Nat):Int)+1)^2 from congrArg (fun a : Int => a^2) xe]
    grind
  have ep : T=2*(2*((x/2:Nat):Int)*(((x/2:Nat):Int)+1)-90*(z:Int)^2)+1 := by
    dsimp only [T]
    rw [xs]
    grind
  have to : T%2=1 := by rw [ep]; omega
  have mo : T.natAbs%2=1 := by
    rcases Int.natAbs_eq T with h | h <;> omega
  change T.natAbs^2%2=1
  rw [Nat.pow_mod,mo]

/-- Exact natural-coordinate representation of the already established
characteristic-zero duplication polynomial. -/
theorem doublesTo_natural {x z a b : Nat}
    (eq : DoublesTo 9 20 x z a b) : F x z*b=G x z*a := by
  unfold DoublesTo at eq
  have h := congrArg Int.natAbs eq
  simp only [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast] at h
  change ((x:Int)^2-9*20*(z:Int)^2).natAbs^2*b =
    (4:Int).natAbs*x*z*((x:Int)+9*(z:Int)).natAbs*((x:Int)+20*(z:Int)).natAbs*a at h
  have e9 : ((x:Int)+9*(z:Int)).natAbs=x+9*z := by
    have e : ((x+9*z:Nat):Int)=(x:Int)+9*(z:Int) := by
      simp only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int]
    rw [← e,Int.natAbs_natCast]
  have e20 : ((x:Int)+20*(z:Int)).natAbs=x+20*z := by
    have e : ((x+20*z:Nat):Int)=(x:Int)+20*(z:Int) := by
      simp only [Int.natCast_add,Int.natCast_mul,Int.cast_ofNat_Int]
    rw [← e,Int.natAbs_natCast]
  rw [e9,e20] at h
  exact h

/-- A reduced output denominator acquires exactly two additional
powers of 2. This is a valuation-free proof, using gcd cancellation. -/
theorem exact_dyadic_double {k x z a b : Nat} (hk : 0 < k)
    (inCop : Nat.Coprime x z) (outCop : Nat.Coprime a b)
    (hZ : ExactDyadic k z) (eq : F x z*b=G x z*a) :
    ExactDyadic (k+2) b := by
  obtain ⟨r,hr,ez⟩ := hZ
  have dz : 2 ∣ z := by
    rw [ez]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega : 1 ≤ k)) r
  have zz := Nat.mod_eq_zero_of_dvd dz
  have xo := num_odd_of_den_even inCop zz
  have fOdd := F_odd (z:=z) xo
  have o9 : (x+9*z)%2=1 := by omega
  have o20 : (x+20*z)%2=1 := by omega
  let S := 2^(k+2)
  let O := r*x*(x+9*z)*(x+20*z)
  have Spos : 0 < S := Nat.two_pow_pos _
  have op : O%2=1 := odd_mul (odd_mul (odd_mul hr xo) o9) o20
  have g : G x z=S*O := by
    dsimp only [G,S,O]
    rw [Nat.pow_add,ez]
    grind
  have coS : Nat.Coprime S (F x z) := (two_coprime_of_odd fOdd).pow_left _
  have dB : S ∣ b := coS.dvd_of_dvd_mul_right (by
    rw [Nat.mul_comm b,eq,g]
    exact ⟨O*a,by grind⟩)
  have dG : b ∣ G x z :=
    outCop.symm.dvd_of_dvd_mul_right (by rw [← eq]; exact Nat.dvd_mul_left ..)
  obtain ⟨s,bs⟩ := dB
  have so : s%2=1 := by
    have hd : s ∣ O := by
      rw [bs,g] at dG
      exact (Nat.mul_dvd_mul_iff_left Spos).mp dG
    by_cases ez : s%2=0
    · have bad := Nat.mod_eq_zero_of_dvd
        (Nat.dvd_trans (Nat.dvd_of_mod_eq_zero ez) hd)
      omega
    · omega
  exact ⟨s,so,bs⟩

/-- Multiplication by the same odd factor cannot conceal a higher
dyadic divisibility. -/
theorem exact_dyadic_unique {i j n : Nat} (hi : ExactDyadic i n) (hj : ExactDyadic j n) :
    i=j := by
  have aux {i j : Nat} (ile : i<j) (hs : ExactDyadic i n) (ht : ExactDyadic j n) : False := by
    obtain ⟨r,ro,re⟩ := hs
    obtain ⟨s,_,se⟩ := ht
    have hd : 2^(i+1) ∣ n := by
      rw [se]
      exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) s
    rw [re,Nat.pow_add] at hd
    have bad := Nat.mod_eq_zero_of_dvd ((Nat.mul_dvd_mul_iff_left (Nat.two_pow_pos i)).mp hd)
    omega
  by_cases e : i=j
  · exact e
  · by_cases ilt : i<j
    · exact False.elim (aux ilt hi hj)
    · exact False.elim (aux (by omega) hj hi)

/-- Exact check of the first two tangent steps, including the signs of
the ordinates and the reduced denominator after the second one.
First slope is 7, second slope is -469/60. -/
theorem initial_tangents :
    Cubic 9 20 2 1 22 1 ∧
    Cubic 9 20 16 1 (-120) 1 ∧
    Cubic 9 20 361 3600 (-925091) 216000 ∧
    3*2^2+2*(9+20)*2+9*20=(2:Int)*22*7 ∧
    16=(7:Int)^2-2*2-9-20 ∧
    -120=(7:Int)*(2-16)-22 ∧
    (3*16^2+2*(9+20)*16+9*20)*60=(2:Int)*(-120)*(-469) ∧
    (361:Int)=(-469)^2-(2*16+9+20)*3600 ∧
    (-925091:Int)=(-469)*(16*3600-361)-(-120)*216000 ∧
    Nat.Coprime 361 3600 ∧ ExactDyadic 4 3600 := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,⟨225,?_,?_⟩⟩ <;>
    first | (unfold Cubic; decide +kernel) | decide +kernel

/-- For a trace of actual dyadic multiples starting at 4T, every
reduced denominator has the exact 2-adic exponent 2n+4. -/
theorem actual_dyadic_trace {x z : Nat → Nat}
    (h0 : z 0=3600) (co : ∀ n, Nat.Coprime (x n) (z n))
    (step : ∀ n, DoublesTo 9 20 (x n) (z n) (x (n+1)) (z (n+1))) :
    ∀ n, ExactDyadic (2*n+4) (z n) := by
  intro n
  induction n with
  | zero => rw [h0]; exact initial_tangents.2.2.2.2.2.2.2.2.2.2
  | succ n ih =>
    have out := exact_dyadic_double (by omega : 0 < 2*n+4) (co n) (co (n+1)) ih
      (doublesTo_natural (step n))
    rw [show 2*(n+1)+4=2*n+4+2 by omega]
    exact out

/-- Two actual dyadic multiples cannot even have equal abscissae. A
torsion point would instead give finitely many such abscissae. -/
theorem actual_dyadic_trace_no_repeat {x z : Nat → Nat}
    (h0 : z 0=3600) (co : ∀ n, Nat.Coprime (x n) (z n))
    (step : ∀ n, DoublesTo 9 20 (x n) (z n) (x (n+1)) (z (n+1)))
    {i j : Nat} (eq : x i*z j=x j*z i) : i=j := by
  have d1 : z i ∣ z j := (co i).symm.dvd_of_dvd_mul_left (by rw [eq]; exact Nat.dvd_mul_left ..)
  have d2 : z j ∣ z i := (co j).symm.dvd_of_dvd_mul_left (by rw [← eq]; exact Nat.dvd_mul_left ..)
  have zz : z i=z j := Nat.dvd_antisymm d1 d2
  have e1 := actual_dyadic_trace h0 co step i
  have e2 := actual_dyadic_trace h0 co step j
  rw [zz] at e1
  have ee := exact_dyadic_unique e1 e2
  omega

/-- A point with positive abscissa on this actual curve never has
zero ordinate. This supplies the nonvertical tangent input, not a
group-law premise. -/
theorem positive_point_nonzero_ordinate {x z : Nat} {Y W : Int}
    (hx : 0 < x) (hz : 0 < z) (hw : W≠0) (curve : Cubic 9 20 x z Y W) :
    Y≠0 := by
  intro h
  have wp : 0 < W^2 := by
    have non : W^2≠0 := by
      rw [show W^2=W*W by grind]
      exact Int.mul_ne_zero hw hw
    have := Int.sq_nonneg W
    omega
  have xp : (0:Int) < x := by omega
  have zp : (0:Int) < z := by omega
  have rhs : 0 < W^2*(x:Int)*((x:Int)+9*(z:Int))*((x:Int)+20*(z:Int)) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos wp xp) (by omega)) (by omega)
  unfold Cubic at curve
  rw [h] at curve
  have eql : W^2*(x:Int)*((x:Int)+9*(z:Int))*((x:Int)+20*(z:Int))=0 :=
    curve.symm.trans (by simp)
  omega

/-- The finite doubled abscissa stays positive once the old reduced
denominator is even. This makes the full positive-affine trace
inductive using only the ordinary group tangent formula. -/
theorem next_positive {x z b : Nat} {a : Int}
    (hZ : z%2=0) (hz : 0 < z) (hb : 0 < b) (cop : Nat.Coprime x z)
    (h : DoublesTo 9 20 x z a b) : 0 < a := by
  have xo := num_odd_of_den_even cop hZ
  have odd := F_odd (z:=z) xo
  let N := (x:Int)^2-180*(z:Int)^2
  have n0 : N ≠ 0 := by
    intro he
    change N.natAbs^2%2=1 at odd
    rw [he] at odd
    contradiction
  have np : 0 < N^2 := by
    have hn : N^2≠0 := by
      rw [show N^2=N*N by grind]
      exact Int.mul_ne_zero n0 n0
    have := Int.sq_nonneg N
    omega
  have x0 : (0:Int) < x := by omega
  have z0 : (0:Int) < z := by omega
  have b0 : (0:Int) < b := by omega
  have gp : 0 < 4*(x:Int)*(z:Int)*((x:Int)+9*(z:Int))*((x:Int)+20*(z:Int)) :=
    Int.mul_pos (Int.mul_pos (Int.mul_pos (Int.mul_pos (by decide) x0) z0) (by omega)) (by omega)
  unfold DoublesTo at h
  change N^2*(b:Int)=4*(x:Int)*(z:Int)*((x:Int)+9*(z:Int))*((x:Int)+20*(z:Int))*a at h
  exact Int.pos_of_mul_pos_right (h ▸ Int.mul_pos np b0) gp

/-- Alternative reduction controls, not fresh point counts:
2T has the residues of -T at 7, and 4T has the finite residues
of (0,0) at 19. Exact rational denominators are invertible. -/
theorem reduction_controls :
    (16:Int)%7=2%7 ∧ (-120:Int)%7=(-22)%7 ∧ (22:Int)%7≠0 ∧
    (361:Int)%19=0 ∧ (-925091:Int)%19=0 ∧ (3600:Int)%19≠0 ∧ (216000:Int)%19≠0 := by
  decide +kernel

end StrongRudin.Quartet.Pilot01211.Nontorsion

#print axioms StrongRudin.Quartet.Pilot01211.Nontorsion.initial_tangents
#print axioms StrongRudin.Quartet.Pilot01211.Nontorsion.exact_dyadic_double
#print axioms StrongRudin.Quartet.Pilot01211.Nontorsion.actual_dyadic_trace
#print axioms StrongRudin.Quartet.Pilot01211.Nontorsion.actual_dyadic_trace_no_repeat
#print axioms StrongRudin.Quartet.Pilot01211.Nontorsion.positive_point_nonzero_ordinate
#print axioms StrongRudin.Quartet.Pilot01211.Nontorsion.next_positive
#print axioms StrongRudin.Quartet.Pilot01211.Nontorsion.reduction_controls
