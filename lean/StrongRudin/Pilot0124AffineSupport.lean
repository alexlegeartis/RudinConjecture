import Lean
set_option autoImplicit false
namespace StrongRudin.Quartet.Pilot0124.AffineSupport

private theorem plus_constant (x : Rat) (k : Int) :
    x+(k:Rat)=Rat.divInt (x.num+k*x.den) x.den := by
  have hx : (x.den:Int)≠0 := by exact_mod_cast x.den_nz
  have hk : Rat.divInt k 1=(k:Rat) := by rw [Rat.divInt_eq_div,Rat.intCast_one,Rat.div_def]; rw [show (1:Rat)⁻¹=1 by decide +kernel,Rat.mul_one]
  rw [← hk,← Rat.num_divInt_den x,Rat.divInt_add_divInt _ _ hx (by decide)]
  simp

theorem reduced_equation (x y : Rat) (on : y^2=x*(x+2)*(x+6)) :
    y.den*y.den = x.den^3 ∧
    y.num*y.num = x.num*(x.num+2*x.den)*(x.num+6*x.den) := by
  let A : Int := x.num*(x.num+2*x.den)*(x.num+6*x.den)
  let D : Nat := x.den^3
  have xD (k : Int) : Nat.Coprime (x.num+k*x.den).natAbs x.den := by
    change Nat.gcd _ _=1
    have hh : Int.gcd (x.num+k*x.den) x.den=1 := by
      rw [Int.gcd_add_mul_right_left]
      simpa only [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast] using x.reduced
    simpa only [Int.gcd_eq_natAbs_gcd_natAbs,Int.natAbs_natCast] using hh
  have A0 : Nat.Coprime A.natAbs D := by
    dsimp [A,D]
    rw [Int.natAbs_mul,Int.natAbs_mul]
    exact (((x.reduced.mul_left (xD 2)).mul_left (xD 6))).pow_right 3
  have B0 : Nat.Coprime (y.num*y.num).natAbs (y.den*y.den) := by
    rw [Int.natAbs_mul]
    exact (y.reduced.mul_left y.reduced).mul_right (y.reduced.mul_left y.reduced)
  have Dz : D≠0 := by
    dsimp [D]
    exact Nat.ne_of_gt (Nat.pow_pos x.den_pos)
  have Bz : y.den*y.den≠0 := Nat.mul_ne_zero y.den_nz y.den_nz
  have rE : Rat.divInt (y.num*y.num) (y.den*y.den : Nat) = Rat.divInt A D := by
    have cast_2 : (2:Rat)=((2:Int):Rat) := rfl
    have cast_6 : (6:Rat)=((6:Int):Rat) := rfl
    rw [Int.natCast_mul,← Rat.divInt_mul_divInt,Rat.num_divInt_den]
    rw [show y*y=y^2 by grind,on,cast_2,cast_6,plus_constant,plus_constant]
    calc
      x * Rat.divInt (x.num+2*x.den) x.den * Rat.divInt (x.num+6*x.den) x.den =
          Rat.divInt x.num x.den * Rat.divInt (x.num+2*x.den) x.den *
            Rat.divInt (x.num+6*x.den) x.den := congrArg
          (fun t => t * Rat.divInt (x.num+2*x.den) x.den * Rat.divInt (x.num+6*x.den) x.den)
          (Rat.num_divInt_den x).symm
      _ = Rat.divInt A D := by
        rw [Rat.divInt_mul_divInt,Rat.divInt_mul_divInt]
        dsimp [A,D]
        congr 1
        grind
  rw [Rat.divInt_ofNat,Rat.divInt_ofNat,← Rat.normalize_eq_mkRat Bz,
    ← Rat.normalize_eq_mkRat Dz,Rat.normalize_eq_mk' _ _ _ B0,Rat.normalize_eq_mk' _ _ _ A0] at rE
  exact ⟨congrArg Rat.den rE,congrArg Rat.num rE⟩

#print axioms reduced_equation
theorem square_cube_implies_square {A B : Nat} (ha : 0<A) (equ : B*B=A^3) :
    ∃ w : Nat, 0<w ∧ A=w*w ∧ B=A*w := by
  let g := Nat.gcd A B
  have hg : 0<g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left A B) ha
  let a := A/g
  let b := B/g
  have heA : a*g=A := Nat.div_mul_cancel (Nat.gcd_dvd_left A B)
  have heB : b*g=B := Nat.div_mul_cancel (Nat.gcd_dvd_right A B)
  have cp : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hg
  have h : b*b=a^3*g := by
    have h1 : (b*b)*(g*g)=(a^3*g)*(g*g) := by
      calc
        (b*b)*(g*g)=(b*g)*(b*g) := by grind
        _=(a*g)^3 := by rw [heA,heB,equ]
        _=(a^3*g)*(g*g) := by grind
    exact Nat.mul_right_cancel (Nat.mul_pos hg hg) h1
  have dvd : a∣b*b := by
    refine ⟨a*a*g,?_⟩
    rw [h]
    grind
  have a1 : a=1 := (cp.mul_right cp).eq_one_of_dvd dvd
  have ag : A=g := by rw [a1,Nat.one_mul] at heA; exact heA.symm
  have bb : b*b=A := by rw [h,a1,← ag]; simp
  have eh : B=A*b := by rw [← heB,ag,Nat.mul_comm]
  have bp : 0<b := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.zero_mul] at bb
    omega
  exact ⟨b,bp,bb.symm,eh⟩

theorem denominator_chart (x y : Rat) (on : y^2=x*(x+2)*(x+6)) :
    ∃ w : Nat, 0<w ∧ x.den=w*w ∧ y.den=w^3 ∧
      x.num.natAbs.Coprime w ∧
      y.num*y.num =
        x.num*(x.num+2*((w:Int)*(w:Int)))*(x.num+6*((w:Int)*(w:Int))) := by
  obtain ⟨eqD,eqN⟩ := reduced_equation x y on
  obtain ⟨w,wp,ex,ey⟩ := square_cube_implies_square x.den_pos eqD
  have h : y.den=w^3 := by rw [ey,ex]; grind
  refine ⟨w,wp,ex,h,?_,?_⟩
  · have hdiv : w∣x.den := ⟨w,ex⟩
    exact Nat.Coprime.coprime_dvd_right hdiv x.reduced
  · rw [ex,Int.natCast_mul] at eqN
    exact eqN

#print axioms denominator_chart
theorem same_real_component {X Y w : Int} (wp : 0<w)
    (nz0 : X≠0) (nz2 : X+2*w*w≠0) (nz6 : X+6*w*w≠0)
    (eq : Y*Y=X*(X+2*w*w)*(X+6*w*w)) :
    0<X+6*w*w ∧ (0<X ∨ X+2*w*w<0) := by
  have wp2 : 0<w*w := Int.mul_pos wp wp
  have hsum2 : 2*w*w=2*(w*w) := by grind
  have hsum6 : 6*w*w=6*(w*w) := by grind
  rw [hsum2] at nz2 eq ⊢
  rw [hsum6] at nz6 eq ⊢
  have nonneg : 0≤Y*Y := by
    by_cases h : 0≤Y
    · exact Int.mul_nonneg h h
    · have hy : 0≤-Y := by omega
      have hh := Int.mul_nonneg hy hy
      rwa [show (-Y)*(-Y)=Y*Y by grind] at hh
  have h6 : 0<X+6*(w*w) := by
    by_cases h : 0<X+6*(w*w)
    · exact h
    · have p : 0<X*(X+2*(w*w)) := Int.mul_pos_of_neg_of_neg (by omega) (by omega)
      have n : X*(X+2*(w*w))*(X+6*(w*w))<0 := Int.mul_neg_of_pos_of_neg p (by omega)
      omega
  refine ⟨h6,?_⟩
  by_cases h : 0<X
  · exact Or.inl h
  · right
    by_cases hh : X+2*(w*w)<0
    · exact hh
    · have n : X*(X+2*(w*w))<0 := Int.mul_neg_of_neg_of_pos (by omega) (by omega)
      have v : X*(X+2*(w*w))*(X+6*(w*w))<0 := Int.mul_neg_of_neg_of_pos n h6
      omega

/-- A prime-like p not dividing a gap cannot divide both translated factors;
the divisibility-homomorphism formulation is enough to apply any actual prime. -/
theorem no_shared_factor {X : Int} {p w : Nat} {i j : Int} (pBig : 1<p)
    (cp : X.natAbs.Coprime w)
    (prime : ∀ a b : Int, (p:Int)∣a*b → (p:Int)∣a ∨ (p:Int)∣b)
    (gap : ¬ (p:Int)∣(j-i))
    (hi : (p:Int)∣X+i*((w:Int)*(w:Int)))
    (hj : (p:Int)∣X+j*((w:Int)*(w:Int))) : False := by
  have dw : ¬ (p:Int)∣(w:Int) := by
    intro hw
    have hterm : (p:Int)∣i*((w:Int)*(w:Int)) :=
      Int.dvd_trans hw (Int.dvd_trans (Int.dvd_mul_right (w:Int) (w:Int))
        (Int.dvd_mul_left i ((w:Int)*(w:Int))))
    have H : (p:Int)∣X := by
      have hv := Int.dvd_sub hi hterm
      rwa [show X+i*((w:Int)*(w:Int))-i*((w:Int)*(w:Int))=X by omega] at hv
    have DX : p∣X.natAbs := by
      have e := Int.natAbs_dvd_natAbs.mpr H
      simpa only [Int.natAbs_natCast] using e
    have wD := Int.ofNat_dvd.mp hw
    have d := Nat.dvd_gcd DX wD
    rw [show Nat.gcd X.natAbs w=1 from cp] at d
    have hle := Nat.le_of_dvd (by decide : 0<1) d
    omega
  have differences := Int.dvd_sub hj hi
  rw [show (X+j*((w:Int)*(w:Int)))-(X+i*((w:Int)*(w:Int)))=
      (j-i)*((w:Int)*(w:Int)) by grind] at differences
  rcases prime _ _ differences with h|h
  · exact gap h
  · exact (prime _ _ h).elim dw dw

#print axioms same_real_component
#print axioms no_shared_factor
def ExactOrder (p : Int) (k : Nat) (x : Int) : Prop :=
  ∃ z : Int, x=p^k*z ∧ ¬p∣z

theorem has_order {p : Nat} (pBig : 1<p) {x : Int} (hx : x≠0) :
    ∃ k : Nat, ExactOrder (p:Int) k x := by
  have aux (n : Nat) : ∀ z : Int, z.natAbs=n → z≠0 → ∃ k : Nat, ExactOrder (p:Int) k z := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro z he hz
      by_cases hp : (p:Int)∣z
      · obtain ⟨r,er⟩ := hp
        have rn : r≠0 := by intro zz; rw [zz,Int.mul_zero] at er; exact hz er
        have ra : 0<r.natAbs := Nat.pos_of_ne_zero (fun h => rn (Int.natAbs_eq_zero.mp h))
        have er' : n=p*r.natAbs := by rw [← he,er,Int.natAbs_mul,Int.natAbs_natCast]
        have hlt : r.natAbs<n := by
          rw [er']
          simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right pBig ra
        obtain ⟨k,q,hq,nq⟩ := ih _ hlt r rfl rn
        refine ⟨k+1,q,?_,nq⟩
        rw [er,hq,Int.pow_succ]
        grind
      · exact ⟨0,z,by simp,hp⟩
  exact aux _ x rfl hx

theorem order_mul {p a b : Int} {m n : Nat}
    (prime : ∀ x y : Int, p∣x*y → p∣x ∨ p∣y)
    (ha : ExactOrder p m a) (hb : ExactOrder p n b) : ExactOrder p (m+n) (a*b) := by
  obtain ⟨u,eu,hu⟩ := ha
  obtain ⟨v,ev,hv⟩ := hb
  refine ⟨u*v,?_,fun h => (prime _ _ h).elim hu hv⟩
  rw [eu,ev,Int.pow_add]
  grind

theorem order_unique {p x : Int} {m n : Nat} (hp : p≠0)
    (hm : ExactOrder p m x) (hn : ExactOrder p n x) : m=n := by
  have no_lt {a b : Nat} (lt : a<b)
      (h1 : ExactOrder p a x) (h2 : ExactOrder p b x) : False := by
    obtain ⟨u,eu,nu⟩ := h1
    obtain ⟨v,ev,_⟩ := h2
    have E : p^a*u=p^a*(p^(b-a)*v) := by
      calc
        p^a*u=x := eu.symm
        _=p^b*v := ev
        _=p^a*(p^(b-a)*v) := by rw [← Int.mul_assoc,← Int.pow_add,show a+(b-a)=b by omega]
    have eq := Int.eq_of_mul_eq_mul_left (Int.pow_ne_zero hp) E
    apply nu
    refine ⟨p^(b-a-1)*v,?_⟩
    rw [eq,show b-a=(b-a-1)+1 by omega,Int.pow_succ]
    grind
  by_cases EQ : m=n
  · exact EQ
  · by_cases h : m<n
    · exact False.elim (no_lt h hm hn)
    · exact False.elim (no_lt (show n<m from by omega) hn hm)

theorem isolated_even {p X U V Y : Int} {m : Nat} (hp : p≠0)
    (prime : ∀ a b : Int, p∣a*b → p∣a ∨ p∣b)
    (hu : ¬p∣U) (hv : ¬p∣V) (hx : ExactOrder p m X)
    (hy : ∃ k : Nat, ExactOrder p k Y)
    (sq : Y*Y=X*U*V) : m%2=0 := by
  obtain ⟨k,hk⟩ := hy
  have A : ExactOrder p 0 U := ⟨U,by simp,hu⟩
  have B : ExactOrder p 0 V := ⟨V,by simp,hv⟩
  have H : ExactOrder p m (Y*Y) := by
    rw [sq]
    exact order_mul prime (order_mul prime hx A) B
  have E := order_unique hp H (order_mul prime hk hk)
  omega

#print axioms has_order
#print axioms order_unique
#print axioms isolated_even

/-- Every exact exponent above any prime avoiding all factor gaps is even. -/
theorem three_even_orders_outside {p w : Nat} {X Y : Int} (pBig : 1<p)
    (cp : X.natAbs.Coprime w)
    (prime : ∀ a b : Int, (p:Int)∣a*b → (p:Int)∣a ∨ (p:Int)∣b)
    (g2 : ¬ (p:Int)∣(2:Int)) (g4 : ¬ (p:Int)∣(4:Int)) (g6 : ¬ (p:Int)∣(6:Int))
    (Yn : Y≠0)
    (sq : Y*Y=X*(X+2*((w:Int)*(w:Int)))*(X+6*((w:Int)*(w:Int)))) :
    ∀ {i m : Nat}, (i=0 ∨ i=2 ∨ i=6) →
      ExactOrder (p:Int) m (X+(i:Int)*((w:Int)*(w:Int))) → m%2=0 := by
  intro i m cases Ho
  have hp : (p:Int)≠0 := by omega
  have ex := has_order pBig Yn
  let U := X+2*((w:Int)*(w:Int))
  let V := X+6*((w:Int)*(w:Int))
  have hXZ : (p:Int)∣X → (p:Int)∣U → False := by
    intro A B
    exact no_shared_factor (i := 0) (j := 2) pBig cp prime (by simpa using g2)
      (by simpa using A) B
  have hXV : (p:Int)∣X → (p:Int)∣V → False := by
    intro A B
    exact no_shared_factor (i := 0) (j := 6) pBig cp prime (by simpa using g6)
      (by simpa using A) B
  have hUV : (p:Int)∣U → (p:Int)∣V → False := by
    intro A B
    exact no_shared_factor (i := 2) (j := 6) pBig cp prime (by simpa using g4) A B
  have lift {Z : Int} (H : ExactOrder (p:Int) m Z) (m0 : m≠0) : (p:Int)∣Z := by
    obtain ⟨r,e,_⟩ := H
    refine ⟨(p:Int)^(m-1)*r,?_⟩
    rw [e,show m=(m-1)+1 by omega,Int.pow_succ]
    grind
  by_cases hm : m=0
  · omega
  rcases cases with rfl|rfl|rfl
  · have Ho' : ExactOrder (p:Int) m X := by simpa using Ho
    have div := lift Ho' hm
    exact isolated_even hp prime (hXZ div) (hXV div) Ho' ex sq
  · have Ho' : ExactOrder (p:Int) m U := Ho
    have div := lift Ho' hm
    have E : Y*Y=U*X*V := sq.trans (by dsimp [U,V]; grind)
    exact isolated_even hp prime (fun h => hXZ h div) (hUV div) Ho' ex E
  · have Ho' : ExactOrder (p:Int) m V := Ho
    have div := lift Ho' hm
    have E : Y*Y=V*X*U := sq.trans (by dsimp [U,V]; grind)
    exact isolated_even hp prime (fun h => hXV h div) (fun h => hUV h div) Ho' ex E

#print axioms three_even_orders_outside
theorem no_odd_order_middle {p w : Nat} {X Y : Int} (pBig : 1<p)
    (cp : X.natAbs.Coprime w)
    (prime : ∀ a b : Int, (p:Int)∣a*b → (p:Int)∣a ∨ (p:Int)∣b)
    (g2 : ¬ (p:Int)∣(2:Int)) (Yn : Y≠0)
    (sq : Y*Y=X*(X+2*((w:Int)*(w:Int)))*(X+6*((w:Int)*(w:Int))))
    {m : Nat} (order : ExactOrder (p:Int) m (X+2*((w:Int)*(w:Int)))) :
    m%2=0 := by
  let U := X+2*((w:Int)*(w:Int))
  let V := X+6*((w:Int)*(w:Int))
  have h4 : ¬ (p:Int)∣(4:Int) := by
    intro H
    exact (prime 2 2 H).elim g2 g2
  by_cases h : m=0
  · omega
  have dv : (p:Int)∣U := by
    obtain ⟨r,E,_⟩ := order
    refine ⟨(p:Int)^(m-1)*r,?_⟩
    change U=(p:Int)^m*r at E
    rw [E,show m=(m-1)+1 by omega,Int.pow_succ]
    grind
  have x0 : ¬(p:Int)∣X := by
    intro H
    exact no_shared_factor (i:=0) (j:=2) pBig cp prime (by simpa using g2)
      (by simpa using H) dv
  have v0 : ¬(p:Int)∣V := by
    intro H
    exact no_shared_factor (i:=2) (j:=6) pBig cp prime (by simpa using h4) dv H
  have e : Y*Y=U*X*V := sq.trans (by dsimp [U,V]; grind)
  exact isolated_even (by omega) prime x0 v0 order (has_order pBig Yn) e

#print axioms no_odd_order_middle
end StrongRudin.Quartet.Pilot0124.AffineSupport
