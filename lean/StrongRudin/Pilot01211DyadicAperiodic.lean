import StrongRudin.Pilot01211Nontorsion
set_option autoImplicit false
namespace StrongRudin.Quartet.Pilot01211.DyadicChart
open SecantSaturation Nontorsion

theorem num_label (r : Rat) : r*(r.den:Rat)=(r.num:Rat) := by
  have hz : (r.den:Rat)≠0 := by
    have H : (r.den:Int)≠0 := by exact_mod_cast r.den_nz
    intro e
    exact H (Rat.intCast_inj.mp (show ((r.den:Int):Rat)=((0:Int):Rat) from e))
  have e := Rat.num_divInt_den r
  rw [Rat.divInt_eq_div,Rat.intCast_natCast] at e
  calc
    r*(r.den:Rat)=((r.num:Rat)/(r.den:Rat))*(r.den:Rat) := congrArg (fun c : Rat => c*(r.den:Rat)) e.symm
    _=(r.num:Rat) := Rat.div_mul_cancel hz

set_option maxHeartbeats 0 in
theorem rat_to_doublesTo (x X : Rat)
    (hd : (x^2-180)^2=4*x*(x+9)*(x+20)*X) :
    DoublesTo 9 20 x.num x.den X.num X.den := by
  unfold DoublesTo
  apply Rat.intCast_inj.mp
  simp only [Rat.intCast_mul,Rat.intCast_sub,Rat.intCast_add,Rat.intCast_pow,
    Rat.intCast_ofNat,Rat.intCast_natCast]
  rw [← num_label x,← num_label X]
  let z := (x.den:Rat)
  let b := (X.den:Rat)
  change ((x*z)^2-9*20*z^2)^2*b =
    4*(x*z)*z*(x*z+9*z)*(x*z+20*z)*(X*b)
  calc
    ((x*z)^2-9*20*z^2)^2*b = (x^2-180)^2*(z^4*b) := by grind
    _ = (4*x*(x+9)*(x+20)*X)*(z^4*b) := by rw [hd]
    _ = 4*(x*z)*z*(x*z+9*z)*(x*z+20*z)*(X*b) := by grind

theorem num_positive (r : Rat) (h : 0<r) : 0<r.num := by
  have t := (Rat.lt_iff 0 r).mp h
  simpa using t

/-- Positivity and the exact dyadic exponent propagate for any valid
affine tangent output, starting from actual Rat values. -/
theorem positive_exact_next {x X : Rat} {k : Nat} (kx : 0<k)
    (xp : 0<x) (hx : ExactDyadic k x.den)
    (ht : (x^2-180)^2=4*x*(x+9)*(x+20)*X) :
    0<X ∧ ExactDyadic (k+2) X.den := by
  have npos := num_positive x xp
  have dx : ((x.num.toNat:Nat):Int)=x.num := Int.toNat_of_nonneg (by omega)
  have cpX : Nat.Coprime x.num.toNat x.den := by
    have h := x.reduced
    have z : x.num.natAbs=x.num.toNat := by
      apply Int.natCast_inj.mp
      rw [dx,Int.natAbs_of_nonneg (by omega)]
    simpa only [z] using h
  have div : 2∣x.den := by
    obtain ⟨r,_,re⟩ := hx
    rw [re]
    exact Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega : 1≤k)) r
  have H := rat_to_doublesTo x X ht
  rw [← dx] at H
  have Xp := next_positive (Nat.mod_eq_zero_of_dvd div) x.den_pos X.den_pos cpX H
  have XpR : 0<X := by
    apply (Rat.lt_iff 0 X).mpr
    simpa using Xp
  have dX : ((X.num.toNat:Nat):Int)=X.num := Int.toNat_of_nonneg (by omega)
  have cpY : Nat.Coprime X.num.toNat X.den := by
    have h := X.reduced
    have z : X.num.natAbs=X.num.toNat := by
      apply Int.natCast_inj.mp
      rw [dX,Int.natAbs_of_nonneg (by omega)]
    simpa only [z] using h
  rw [←dX] at H
  exact ⟨XpR,exact_dyadic_double kx cpX cpY hx (doublesTo_natural H)⟩

theorem seed4 : 0<(361/3600:Rat) ∧ ExactDyadic 4 (361/3600:Rat).den := by
  refine ⟨by decide +kernel,225,by decide,by decide +kernel⟩

#print axioms num_label
#print axioms rat_to_doublesTo
#print axioms positive_exact_next
#print axioms seed4
theorem no_repeat_on_positive_dyadic_trace (x : Nat → Rat)
    (seed : x 0=361/3600)
    (twice : ∀ n, (x n ^ 2-180)^2=4*x n*(x n+9)*(x n+20)*x (n+1)) :
    ∀ i j, x i=x j → i=j := by
  have invariant (n : Nat) : 0<x n ∧ ExactDyadic (2*n+4) (x n).den := by
    induction n with
    | zero => rw [seed]; exact seed4
    | succ n ih =>
      have S := positive_exact_next (by omega : 0<2*n+4) ih.1 ih.2 (twice n)
      rw [show 2*(n+1)+4=2*n+4+2 by omega]
      exact S
  intro i j eq
  have e := (invariant i).2
  rw [eq] at e
  have h := exact_dyadic_unique e (invariant j).2
  omega

/-- A rational coordinate orbit injective on powers of 2 cannot be periodic
in its integer index. This is the torsion contradiction without field reduction. -/
theorem powers_force_aperiodic (f : Nat → Rat)
    (inj : ∀ i j, f (2^i)=f (2^j) → i=j) :
    ∀ d, 0<d → ¬ ∀ n, f (n+d)=f n := by
  intro d pos per
  have rem (n : Nat) : f n=f (n%d) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases l : n<d
      · rw [Nat.mod_eq_of_lt l]
      · calc
        f n=f ((n-d)+d) := congrArg f (by omega)
        _=f (n-d) := per _
        _=f ((n-d)%d) := ih _ (by omega)
        _=f (n%d) := congrArg f ((Nat.add_mod_right (n-d) d).symm.trans
          (congrArg (fun v : Nat => v%d) (by omega)))
  let g : Nat → Nat := fun i => 2^i%d
  have pwi : ((List.range (d+1)).map g).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp (R:=fun a b : Nat => a≠b)
    · intro a b H E
      apply H
      apply inj
      exact (rem _).trans (congrArg f E |>.trans (rem _).symm)
    · exact List.nodup_range
  have subset : (List.range (d+1)).map g ⊆ List.range d := by
    intro t ht
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp ht
    exact List.mem_range.mpr (Nat.mod_lt _ pos)
  have hLe := pwi.length_le_of_subset subset
  rw [List.length_map,List.length_range,List.length_range] at hLe
  omega

#print axioms no_repeat_on_positive_dyadic_trace
#print axioms powers_force_aperiodic
set_option maxHeartbeats 0 in
theorem tangent_cross (x Y m X : Rat)
    (hc : Y^2=x*(x+9)*(x+20))
    (slope : 2*Y*m=3*x^2+58*x+180)
    (out : X=m^2-29-2*x) :
    (x^2-180)^2=4*x*(x+9)*(x+20)*X := by
  have q : (2*Y)^2*X=(x^2-180)^2 := by
    rw [out]
    calc
      (2*Y)^2*(m^2-29-2*x)=((2*Y)*m)^2-(2*Y)^2*(29+2*x) := by grind
      _=(x^2-180)^2 := by rw [slope]; grind
  have k : (2*Y)^2=4*x*(x+9)*(x+20) := by grind
  rw [k] at q
  exact q.symm
#print axioms tangent_cross
end StrongRudin.Quartet.Pilot01211.DyadicChart
