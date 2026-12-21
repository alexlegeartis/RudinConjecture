import Lean

/-! Arithmetic of the infinity chart for y²=x(x+u)(x+v). No group
law or reduction theorem is inferred just from this file; it supplies
that chart's closure once points satisfy the usual addition polynomial. -/
namespace StrongRudin.Quartet.InfinityKernel

structure Reduced where
  num : Int
  den : Nat
  den_pos : 0 < den
  primitive : Nat.Coprime num.natAbs den

abbrev XCoord := Option Reduced

def AtInfinity (p : Nat) : XCoord → Prop
  | none => True
  | some a => p ∣ a.den

/-- The denominator-cleared R(t) in §6, with t=a/b. -/
def R (u v X Z Y W a b : Int) : Int :=
  ((X*Y+u*v*Z*W)*b-a*(X*W+Y*Z))^2 -
    4*X*Y*Z*W*(a+u*b)*(a+v*b)

/-- The curve's three addition cases: identity, vertical line (output
infinity), or finite x-coordinate satisfying R. This includes the
diagonal, where the same R degenerates to a linear polynomial. -/
def AdditionCoordinates (u v : Int) (X Y Q : XCoord) : Prop :=
  match X,Y,Q with
  | none,Y,Q => Q=Y
  | X,none,Q => Q=X
  | some _,some _,none => True
  | some x,some y,some q => R u v x.num x.den y.num y.den q.num q.den=0

/-- Core arithmetic consequence of R(a:b)=0 for two inputs reducing
to infinity: p divides (X*Y*b)^2. This is true for any positive p;
no discriminant assumption and no valuation library are required. -/
theorem polynomial_root_divisibility {p Z W b : Nat} {u v X Y a : Int}
    (hZ : p ∣ Z) (hW : p ∣ W)
    (hR : R u v X Z Y W a b=0) :
    p ∣ (X.natAbs*Y.natAbs*b)^2 := by
  obtain ⟨zd,eZ⟩ := hZ
  obtain ⟨wd,eW⟩ := hW
  let M : Int := X*Y*(b:Int)
  let L : Int := (X*Y+u*v*(Z:Int)*(W:Int))*(b:Int)-a*(X*(W:Int)+Y*(Z:Int))
  let K : Int := (u*v*(zd:Int)*(W:Int))*(b:Int)-a*(X*(wd:Int)+Y*(zd:Int))
  have cZ : (Z:Int)=(p:Int)*(zd:Int) := by rw [eZ,Int.natCast_mul]
  have cW : (W:Int)=(p:Int)*(wd:Int) := by rw [eW,Int.natCast_mul]
  have eL : L=M+(p:Int)*K := by
    dsimp only [L,M,K]
    rw [cZ,cW]
    grind
  have dL : (p:Int) ∣ L^2 := by
    refine ⟨4*X*Y*(zd:Int)*(W:Int)*(a+u*(b:Int))*(a+v*(b:Int)), ?_⟩
    have e := Int.sub_eq_zero.mp hR
    change L^2=4*X*Y*(Z:Int)*(W:Int)*(a+u*(b:Int))*(a+v*(b:Int)) at e
    rw [e,cZ]
    grind
  have dD : (p:Int) ∣ L^2-M^2 := by
    refine ⟨2*M*K+(p:Int)*K^2, ?_⟩
    rw [eL]
    grind
  have dM := Int.dvd_sub dL dD
  have eM : L^2-(L^2-M^2)=M^2 := by grind
  rw [eM] at dM
  have h := Int.natAbs_dvd_natAbs.mpr dM
  simpa only [Int.natAbs_natCast,Int.natAbs_pow,Int.natAbs_mul,M] using h

/-- If p is prime, a finite sum of two p-nonintegral points has
p-nonintegral abscissa. Only the elementary prime divisor/coprime
alternative is used. -/
theorem addition_closed {p : Nat} (hp : 1 < p)
    (split : ∀ m : Nat, p ∣ m ∨ Nat.Coprime p m)
    {u v : Int} {X Y Q : XCoord} (hx : AtInfinity p X) (hy : AtInfinity p Y)
    (add : AdditionCoordinates u v X Y Q) : AtInfinity p Q := by
  cases X with
  | none =>
    change Q=Y at add
    rw [add]
    exact hy
  | some x =>
    cases Y with
    | none =>
      change Q=some x at add
      rw [add]
      exact hx
    | some y =>
      cases Q with
      | none => trivial
      | some q =>
        change p ∣ x.den at hx
        change p ∣ y.den at hy
        change p ∣ q.den
        change R u v x.num x.den y.num y.den q.num q.den=0 at add
        rcases split q.den with hd | hq
        · exact hd
        · have coX := x.primitive.symm.coprime_dvd_left hx
          have coY := y.primitive.symm.coprime_dvd_left hy
          have coB := ((coX.mul_right coY).mul_right hq).pow_right 2
          have hd := polynomial_root_divisibility hx hy add
          have eq := coB.eq_one_of_dvd hd
          omega

/-- Repeated addition of any point in this infinity chart remains
there. An actual implementation supplies trace n=x(nP), trace 0=O,
and the one-step coordinate law for nP+P. -/
theorem repeated_atInfinity {p : Nat} (hp : 1 < p)
    (split : ∀ m : Nat, p ∣ m ∨ Nat.Coprime p m)
    {u v : Int} {P : XCoord} (trace : Nat → XCoord) (h0 : trace 0=none)
    (law : ∀ n : Nat, AdditionCoordinates u v (trace n) P (trace (n+1)))
    (hP : AtInfinity p P) : ∀ n : Nat, AtInfinity p (trace n) := by
  intro n
  induction n with
  | zero => rw [h0]; trivial
  | succ n ih => exact addition_closed hp split ih hP (law n)

/-- Reverse the previous implication: if one actual multiple has
finite p-integral x, so does the original point. Covers bad primes
as well, because it needs only the characteristic-zero addition
polynomial and not smoothness of any special fiber. -/
theorem integral_of_integral_multiple {p n : Nat} (hp : 1 < p)
    (split : ∀ m : Nat, p ∣ m ∨ Nat.Coprime p m)
    {u v : Int} {P : XCoord} (trace : Nat → XCoord) (h0 : trace 0=none)
    (law : ∀ n : Nat, AdditionCoordinates u v (trace n) P (trace (n+1)))
    (q : Reduced) (hq : trace n=some q) (hi : ¬p ∣ q.den) :
    ∃ r : Reduced, P=some r ∧ ¬p ∣ r.den := by
  have noInf : ¬ AtInfinity p P := by
    intro h
    have out := repeated_atInfinity hp split trace h0 law h n
    rw [hq] at out
    exact hi out
  cases P with
  | none => exact False.elim (noInf trivial)
  | some r => exact ⟨r,rfl,noInf⟩

/-- Any denominator greater than 1 has a divisor p with the elementary
prime divisor/coprime alternative. No number-theory library is needed. -/
theorem split_divisor : ∀ N : Nat, 1 < N →
    ∃ p : Nat, 1 < p ∧ p ∣ N ∧ (∀ m : Nat, p ∣ m ∨ Nat.Coprime p m) := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N IH =>
    intro hN
    by_cases h : ∃ d : Nat, 1 < d ∧ d < N ∧ d ∣ N
    · obtain ⟨d,d1,dlt,dd⟩ := h
      obtain ⟨p,p1,pd,ps⟩ := IH d dlt d1
      exact ⟨p,p1,Nat.dvd_trans pd dd,ps⟩
    · refine ⟨N,hN,Nat.dvd_refl N,?_⟩
      intro m
      let g := Nat.gcd N m
      by_cases h1 : g=1
      · exact Or.inr h1
      · have gp : 0 < g := Nat.gcd_pos_of_pos_left m (by omega)
        have gle : g ≤ N := Nat.gcd_le_left m (by omega)
        have gg : g=N := by
          by_cases gl : g<N
          · exact False.elim (h ⟨g,by omega,gl,Nat.gcd_dvd_left N m⟩)
          · omega
        have dm : g ∣ m := Nat.gcd_dvd_right N m
        rw [gg] at dm
        exact Or.inl dm

/-- Global analogue: an actual multiple with finite integral abscissa
forces the original abscissa to be finite and integral. The only
curve-specific premise is the addition coordinate law on the actual
trace; no formal-group or reduction theorem is assumed. -/
theorem integral_coord_of_integral_multiple {n : Nat}
    {u v : Int} {P : XCoord} (trace : Nat → XCoord) (h0 : trace 0=none)
    (law : ∀ n : Nat, AdditionCoordinates u v (trace n) P (trace (n+1)))
    (q : Reduced) (hq : trace n=some q) (hi : q.den=1) :
    ∃ r : Reduced, P=some r ∧ r.den=1 := by
  have out (p : Nat) (hp : 1 < p) (alt : ∀ m : Nat, p ∣ m ∨ Nat.Coprime p m) :
      ∃ r : Reduced, P=some r ∧ ¬p ∣ r.den := by
    apply integral_of_integral_multiple hp alt trace h0 law q hq
    rw [hi]
    intro h
    have e := Nat.eq_one_of_dvd_one h
    omega
  cases P with
  | none =>
    obtain ⟨p,hp,_,alt⟩ := split_divisor 2 (by decide)
    obtain ⟨r,e,_⟩ := out p hp alt
    contradiction
  | some r =>
    by_cases h : r.den=1
    · exact ⟨r,rfl,h⟩
    · have rbig : 1 < r.den := by have e := r.den_pos; omega
      obtain ⟨p,hp,pd,alt⟩ := split_divisor r.den rbig
      obtain ⟨t,et,nt⟩ := out p hp alt
      have e : r=t := Option.some.inj et
      exact False.elim (nt (e ▸ pd))

end StrongRudin.Quartet.InfinityKernel

#print axioms StrongRudin.Quartet.InfinityKernel.polynomial_root_divisibility
#print axioms StrongRudin.Quartet.InfinityKernel.addition_closed
#print axioms StrongRudin.Quartet.InfinityKernel.integral_of_integral_multiple
#print axioms StrongRudin.Quartet.InfinityKernel.split_divisor
#print axioms StrongRudin.Quartet.InfinityKernel.integral_coord_of_integral_multiple
