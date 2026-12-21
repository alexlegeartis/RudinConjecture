import StrongRudin.Pilot0124AffineSupport
import StrongRudin.Pilot0124LocalDescent
set_option autoImplicit false
namespace StrongRudin.Quartet.Pilot0124.SignedClasses
open AffineSupport LocalDescent

def Atom (p : Nat) : Prop := 1<p ∧ ∀ d, d∣p → d=1 ∨ d=p

theorem factor_atom {n : Nat} (h : 1<n) : ∃ p, Atom p ∧ p∣n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases H : ∃ d, d∣n ∧ d≠1 ∧ d≠n
    · obtain ⟨d,hd,h1,hn⟩ := H
      have dl : d≤n := Nat.le_of_dvd (by omega) hd
      have dn : d≠0 := by intro e; rw [e,Nat.zero_dvd] at hd; omega
      obtain ⟨p,hp,hpd⟩ := ih d (by omega) (by omega)
      exact ⟨p,hp,Nat.dvd_trans hpd hd⟩
    · refine ⟨n,⟨h,?_⟩,Nat.dvd_refl _⟩
      intro d hd
      by_cases e : d=1
      · exact Or.inl e
      · by_cases f : d=n
        · exact Or.inr f
        · exact False.elim (H ⟨d,hd,e,f⟩)

theorem atom_int {p : Nat} (hp : Atom p) (a b : Int)
    (h : (p:Int)∣a*b) : (p:Int)∣a ∨ (p:Int)∣b := by
  have hD : p∣a.natAbs*b.natAbs := by
    simpa only [Int.natAbs_natCast,Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr h
  by_cases ha : p∣a.natAbs
  · exact Or.inl (Int.natAbs_dvd_natAbs.mp (by simpa only [Int.natAbs_natCast] using ha))
  · have g1 : Nat.gcd p a.natAbs=1 := by
      rcases hp.2 _ (Nat.gcd_dvd_left _ _) with E|E
      · exact E
      · exact False.elim (ha (E ▸ Nat.gcd_dvd_right p a.natAbs))
    have C : Nat.Coprime p a.natAbs := g1
    exact Or.inr (Int.natAbs_dvd_natAbs.mp (by
      simpa only [Int.natAbs_natCast] using C.dvd_of_dvd_mul_left hD))

theorem atom_two : Atom 2 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have h := Nat.le_of_dvd (by decide : 0<2) hd
  have n : d≠0 := by intro e; rw [e,Nat.zero_dvd] at hd; omega
  omega

theorem atom_three : Atom 3 := by
  refine ⟨by decide,?_⟩
  intro d hd
  have h := Nat.le_of_dvd (by decide : 0<3) hd
  have F : ∀ k : Fin 4, k.val∣3 → k.val=1 ∨ k.val=3 := by decide +kernel
  exact F ⟨d,by omega⟩ hd

private theorem positive_order_factor {p n : Nat} (hp : 1<p) (hn : 0<n) :
    ∃ k r : Nat, 0<r ∧ n=p^k*r ∧ ¬p∣r ∧ ExactOrder (p:Int) k (n:Int) := by
  obtain ⟨k,z,e,nd⟩ := has_order hp (x := (n:Int)) (by omega)
  have ps : (0:Int)<(p:Int)^k := by
    have u : (0:Int)<p := by omega
    exact Int.pow_pos u
  have hz : 0<z := by
    by_cases H : 0<z
    · exact H
    · have non := Int.mul_nonpos_of_nonneg_of_nonpos (Int.le_of_lt ps) (by omega : z≤0)
      omega
  have Z : (z.toNat:Int)=z := Int.toNat_of_nonneg (Int.le_of_lt hz)
  have ZZ : n=p^k*z.toNat := by
    apply Int.natCast_inj.mp
    rw [Int.natCast_mul,Int.natCast_pow,Z]
    exact e
  refine ⟨k,z.toNat,by omega,ZZ,?_,⟨z,e,nd⟩⟩
  intro H
  apply nd
  rw [← Z]
  exact Int.ofNat_dvd.mpr H
#print axioms atom_int
#print axioms positive_order_factor
private theorem distinct_atom_not_dvd {p q : Nat} (P : Atom p) (Q : Atom q)
    (neq : p≠q) : ¬(p:Int)∣(q:Int) := by
  intro h
  rcases Q.2 p (Int.ofNat_dvd.mp h) with hp|hp
  · have := P.1
    omega
  · exact neq hp

private theorem prime_power_unit {p q : Nat} (P : Atom p) (Q : Atom q)
    (neq : p≠q) (k : Nat) : ExactOrder (p:Int) 0 ((q:Int)^k) := by
  induction k with
  | zero =>
    refine ⟨1,by simp,?_⟩
    intro h
    have L := Nat.le_of_dvd (by decide : 0<1)
      (Int.ofNat_dvd.mp (show (p:Int)∣((1:Nat):Int) from h))
    have := P.1
    omega
  | succ k ih =>
    rw [Int.pow_succ]
    have Q0 : ExactOrder (p:Int) 0 (q:Int) := ⟨(q:Int),by simp,distinct_atom_not_dvd P Q neq⟩
    exact order_mul (atom_int P) ih Q0

theorem square_part (B n : Nat) (hn : 0<n)
    (ev : ∀ p, Atom p → ¬p∣B → ∀ k, ExactOrder (p:Int) k (n:Int) → k%2=0) :
    ∃ d z : Nat, d∣B ∧ 0<z ∧ n=d*(z*z) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h1 : n=1
    · exact ⟨1,1,Nat.one_dvd _,by decide,by simp [h1]⟩
    obtain ⟨p,P,pd⟩ := factor_atom (by omega : 1<n)
    obtain ⟨k,r,hr,e,npr,ord⟩ := positive_order_factor P.1 hn
    have kp : 0<k := by
      by_cases hk : k=0
      · rw [hk,Nat.pow_zero,Nat.one_mul] at e
        exact False.elim (npr (e ▸ pd))
      · omega
    have pk1 : 1<p^k := by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
      rw [Nat.pow_succ]
      have H := Nat.le_mul_of_pos_left p (Nat.pow_pos (by have := P.1; omega : 0<p) (n := j))
      have := P.1
      omega
    have rlt : r<n := by rw [e]; simpa only [Nat.one_mul] using Nat.mul_lt_mul_of_pos_right pk1 hr
    have rev : ∀ q, Atom q → ¬q∣B → ∀ m, ExactOrder (q:Int) m (r:Int) → m%2=0 := by
      intro q Q qb m o
      by_cases qp : q=p
      · subst q
        have z : ExactOrder (p:Int) 0 (r:Int) :=
          ⟨(r:Int),by simp,fun h => npr (Int.ofNat_dvd.mp h)⟩
        have h := order_unique (by have := P.1; omega : (p:Int)≠0) o z
        omega
      · have H : ExactOrder (q:Int) m (n:Int) := by
          rw [e,Int.natCast_mul,Int.natCast_pow]
          simpa only [Nat.zero_add] using order_mul (atom_int Q) (prime_power_unit Q P qp k) o
        exact ev q Q qb m H
    obtain ⟨d,z,db,zp,rz⟩ := ih r rlt hr rev
    let w := p^(k/2)*z
    have wP : 0<w := Nat.mul_pos (Nat.pow_pos (by have := P.1; omega)) zp
    have ew : w*w=p^(2*(k/2))*(z*z) := by
      dsimp [w]
      rw [show 2*(k/2)=k/2+k/2 by omega,Nat.pow_add]
      grind
    by_cases ke : k%2=0
    · refine ⟨d,w,db,wP,?_⟩
      rw [ew,show 2*(k/2)=k by omega,e,rz]
      grind
    · have PB : p∣B := by
        by_cases dP : p∣B
        · exact dP
        · exact False.elim (ke (ev p P dP k ord))
      have noD : ¬p∣d := fun H => npr (Nat.dvd_trans H (show d∣r from ⟨z*z,rz⟩))
      have pdC : Nat.Coprime p d := by
        change Nat.gcd p d=1
        rcases P.2 _ (Nat.gcd_dvd_left _ _) with H|H
        · exact H
        · exact False.elim (noD (H ▸ Nat.gcd_dvd_right p d))
      refine ⟨p*d,w,pdC.mul_dvd_of_dvd_of_dvd PB db,wP,?_⟩
      rw [show k=(2*(k/2))+1 by omega] at e
      rw [e,rz,ew,Nat.pow_succ]
      grind

#print axioms square_part
private theorem order_neg {p z : Int} {k : Nat} (h : ExactOrder p k z) :
    ExactOrder p k (-z) := by
  obtain ⟨r,e,d⟩ := h
  refine ⟨-r,?_,fun H => d (Int.dvd_neg.mp H)⟩
  rw [e,Int.mul_neg]

theorem signed_square_part (B : Nat) {X : Int} (nz : X≠0)
    (ev : ∀ p, Atom p → ¬p∣B → ∀ k, ExactOrder (p:Int) k X → k%2=0) :
    ∃ d z : Nat, d∣B ∧ 0<d ∧ 0<z ∧
      X = (if 0<X then (d:Int) else -(d:Int))*((z:Int)*(z:Int)) := by
  have absP : 0<X.natAbs := Nat.pos_of_ne_zero (fun h => nz (Int.natAbs_eq_zero.mp h))
  have hpos (pos : 0<X) : (X.natAbs:Int)=X := Int.natAbs_of_nonneg (Int.le_of_lt pos)
  have hneg (neg : ¬0<X) : (X.natAbs:Int)= -X := by
    rw [← Int.natAbs_neg X]
    exact Int.natAbs_of_nonneg (by omega)
  have H : ∀ p, Atom p → ¬p∣B → ∀ k, ExactOrder (p:Int) k (X.natAbs:Int) → k%2=0 := by
    intro p P np k ho
    apply ev p P np k
    by_cases s : 0<X
    · rwa [hpos s] at ho
    · have h := order_neg ho
      simpa only [hneg s,Int.neg_neg] using h
  obtain ⟨d,z,db,zp,rr⟩ := square_part B X.natAbs absP H
  have dp : 0<d := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz,Nat.zero_mul] at rr
    omega
  refine ⟨d,z,db,dp,zp,?_⟩
  have hi : (X.natAbs:Int)=(d:Int)*((z:Int)*(z:Int)) := by
    rw [← Int.natCast_mul,← Int.natCast_mul,rr]
  by_cases s : 0<X
  · rw [if_pos s]
    exact (hpos s).symm.trans hi
  · rw [if_neg s]
    rw [hneg s] at hi
    grind

theorem extracted_factors {X Y : Int} {W : Nat}
    (cp : X.natAbs.Coprime W) (Yn : Y≠0)
    (sq : Y*Y=X*(X+2*((W:Int)*(W:Int)))*(X+6*((W:Int)*(W:Int))))
    (nz : X≠0) (n2 : X+2*((W:Int)*(W:Int))≠0) (n6 : X+6*((W:Int)*(W:Int))≠0) :
    ∀ {i : Nat}, (i=0 ∨ i=2 ∨ i=6) →
      let Z := X+(i:Int)*((W:Int)*(W:Int))
      ∃ d z : Nat, d∣(if i=2 then 2 else 6) ∧ 0<d ∧ 0<z ∧
        Z=(if 0<Z then (d:Int) else -(d:Int))*((z:Int)*(z:Int)) := by
  intro i hi
  let Z := X+(i:Int)*((W:Int)*(W:Int))
  have zn : Z≠0 := by
    rcases hi with rfl|rfl|rfl
    · simpa [Z] using nz
    · exact n2
    · exact n6
  apply signed_square_part _ zn
  intro p P hp k ho
  have prime := atom_int P
  by_cases H : i=2
  · subst i
    simp only [if_true] at hp
    exact no_odd_order_middle P.1 cp prime (fun h => hp (Int.ofNat_dvd.mp h)) Yn sq ho
  · rw [if_neg H] at hp
    have h2 : ¬ (p:Int)∣(2:Int) := by
      intro m
      exact hp (Nat.dvd_trans (Int.ofNat_dvd.mp m) (by decide : 2∣6))
    have h4 : ¬ (p:Int)∣(4:Int) := by
      intro m
      exact (prime 2 2 m).elim h2 h2
    have h6 : ¬ (p:Int)∣(6:Int) := fun h => hp (Int.ofNat_dvd.mp h)
    exact three_even_orders_outside P.1 cp prime h2 h4 h6 Yn sq hi ho

#print axioms signed_square_part
#print axioms extracted_factors

private theorem square_cancel {D Y C : Nat} (hp : 0<D) (on : Y*Y=C*(D*D)) :
    ∃ v : Nat, C=v*v := by
  let g := Nat.gcd D Y
  have hg : 0<g := Nat.pos_of_dvd_of_pos (Nat.gcd_dvd_left _ _) hp
  let d := D/g
  let y := Y/g
  have Nd : d*g=D := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have Ny : y*g=Y := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have cop : Nat.Coprime d y := Nat.coprime_div_gcd_div_gcd hg
  have A : y*y=C*(d*d) := by
    apply Nat.mul_right_cancel (Nat.mul_pos hg hg)
    calc
      (y*y)*(g*g)=(y*g)*(y*g) := by grind
      _=C*((d*g)*(d*g)) := by rw [Ny,Nd,on]
      _=(C*(d*d))*(g*g) := by grind
  have div : d∣y*y := ⟨C*d,by rw [A]; grind⟩
  have E := (cop.mul_right cop).eq_one_of_dvd div
  rw [E] at A
  exact ⟨y,by simpa using A.symm⟩

private def signed (pos : Bool) (d : Nat) : Int := if pos then (d:Int) else -(d:Int)

private theorem candidates_from_product (pos : Bool) {a b c : Nat}
    (ha : a∣6) (hb : b∣2) (hc : c∣6) (hs : ∃ q : Nat, a*b*c=q*q) :
    (signed pos a,signed pos b,(c:Int)) ∈ candidates := by
  have A := Nat.le_of_dvd (by decide : 0<6) ha
  have B := Nat.le_of_dvd (by decide : 0<2) hb
  have C := Nat.le_of_dvd (by decide : 0<6) hc
  obtain ⟨q,Q⟩ := hs
  have v : a*b*c≤72 := Nat.mul_le_mul (Nat.mul_le_mul A B) C
  have nq : q<9 := by
    by_cases H : q<9
    · exact H
    · have T := Nat.mul_le_mul (show 9≤q from by omega) (show 9≤q from by omega)
      omega
  have table : ∀ (p : Bool) (a : Fin 7) (b : Fin 3) (c : Fin 7) (q : Fin 9),
      a.val∣6 → b.val∣2 → c.val∣6 → a.val*b.val*c.val=q.val*q.val →
      (signed p a.val,signed p b.val,(c.val:Int)) ∈ candidates := by decide +kernel
  exact table pos ⟨a,by omega⟩ ⟨b,by omega⟩ ⟨c,by omega⟩ ⟨q,nq⟩ ha hb hc Q

private theorem signed_abs (p : Bool) (a : Nat) : (signed p a).natAbs=a := by
  cases p <;> simp [signed]

/-- Global rational point to a signed triple in the checked eight-class table.
Non-torsion affine case only: zero factors are the three obvious 2-torsion points. -/
theorem rational_signed_classes (x y : Rat) (curve : y^2=x*(x+2)*(x+6)) (yn : y.num≠0) :
    ∃ W : Nat, 0<W ∧ x.den=W*W ∧
      ∃ a b c u v z : Int, admissible a b c=true ∧ 0<u ∧ 0<v ∧ 0<z ∧
        x.num=a*(u*u) ∧ x.num+2*((W:Int)*(W:Int))=b*(v*v) ∧
        x.num+6*((W:Int)*(W:Int))=c*(z*z) := by
  obtain ⟨W,wp,den,_,prim,sq⟩ := denominator_chart x y curve
  let X := x.num
  let Y := y.num
  let U := X+2*((W:Int)*(W:Int))
  let V := X+6*((W:Int)*(W:Int))
  have eq : Y*Y=X*U*V := sq
  have nz0 : X≠0 := by intro H; rw [H,Int.zero_mul,Int.zero_mul] at eq; exact (Int.mul_ne_zero yn yn) eq
  have nz2 : U≠0 := by intro H; rw [H,Int.mul_zero,Int.zero_mul] at eq; exact (Int.mul_ne_zero yn yn) eq
  have nz6 : V≠0 := by intro H; rw [H,Int.mul_zero] at eq; exact (Int.mul_ne_zero yn yn) eq
  have orig (i : Nat) := extracted_factors prim yn sq nz0 nz2 nz6 (i:=i)
  obtain ⟨a,r,ha,_,rp,A⟩ := orig 0 (Or.inl rfl)
  obtain ⟨b,s,hb,_,sp,B⟩ := orig 2 (Or.inr (Or.inl rfl))
  obtain ⟨c,t,hc,_,tp,C⟩ := orig 6 (Or.inr (Or.inr rfl))
  change a∣6 at ha
  change b∣2 at hb
  change c∣6 at hc
  simp only [Int.natCast_zero,Int.zero_mul,Int.add_zero] at A
  change U=(if 0<U then (b:Int) else -(b:Int))*((s:Int)*(s:Int)) at B
  change V=(if 0<V then (c:Int) else -(c:Int))*((t:Int)*(t:Int)) at C
  have T := same_real_component (X:=X) (Y:=Y) (w:=(W:Int))
    (by omega) nz0 (by simpa only [Int.mul_assoc] using nz2)
    (by simpa only [Int.mul_assoc] using nz6) (by simpa only [Int.mul_assoc] using eq)
  have vp : 0<V := by simpa only [V,Int.mul_assoc] using T.1
  rw [if_pos vp] at C
  have signEq : 0<X ↔ 0<U := by
    have Z : 0<X ∨ U<0 := by simpa only [U,Int.mul_assoc] using T.2
    have P : 0<(W:Int)*(W:Int) := Int.mul_pos (by omega) (by omega)
    dsimp [U] at Z ⊢
    grind
  let pos := decide (0<X)
  have Ax : X=signed pos a*((r:Int)*(r:Int)) := by simpa [signed,pos] using A
  have Bu : U=signed pos b*((s:Int)*(s:Int)) := by
    by_cases hX : 0<X
    · have hU := signEq.mp hX
      simpa only [signed,pos,decide_eq_true hX,if_true,if_pos hU] using B
    · have hU : ¬0<U := fun H => hX (signEq.mpr H)
      simpa only [signed,pos,decide_eq_false hX,Bool.false_eq_true,if_false,if_neg hU] using B
  have posprod : 0<r*s*t := Nat.mul_pos (Nat.mul_pos rp sp) tp
  have absE := congrArg Int.natAbs eq
  rw [Ax,Bu,C] at absE
  simp only [Int.natAbs_mul,Int.natAbs_natCast,signed_abs] at absE
  have e : Y.natAbs*Y.natAbs=(a*b*c)*((r*s*t)*(r*s*t)) := absE.trans (by grind)
  have mem := candidates_from_product pos ha hb hc (square_cancel posprod e)
  have primitive_tuple : (W:Int)%2≠0 ∨ (r:Int)%2≠0 ∨ (s:Int)%2≠0 ∨ (t:Int)%2≠0 := by
    by_cases hW : (W:Int)%2≠0
    · exact Or.inl hW
    · right
      left
      intro hr
      have wd : 2∣W := Int.ofNat_dvd.mp (Int.dvd_of_emod_eq_zero (by omega))
      have rd : (2:Int)∣(r:Int) := Int.dvd_of_emod_eq_zero (by omega)
      have xd : (2:Int)∣X := by
        rw [Ax]
        exact Int.dvd_trans rd (Int.dvd_trans (Int.dvd_mul_right (r:Int) (r:Int))
          (Int.dvd_mul_left (signed pos a) ((r:Int)*(r:Int))))
      have Xd := Int.natAbs_dvd_natAbs.mpr xd
      change 2∣X.natAbs at Xd
      have E := Nat.dvd_gcd Xd wd
      rw [show Nat.gcd X.natAbs W=1 from prim] at E
      exact (by decide : ¬ (2:Nat)∣1) E
  have LB : signed pos b*((s:Int)*(s:Int)) = signed pos a*((r:Int)*(r:Int))+2*((W:Int)*(W:Int)) := by
    rw [← Bu,← Ax]
  have LC : (c:Int)*((t:Int)*(t:Int)) = signed pos a*((r:Int)*(r:Int))+6*((W:Int)*(W:Int)) := by
    rw [← C,← Ax]
  have loc := locally_allowed mem primitive_tuple LB LC
  exact ⟨W,wp,den,signed pos a,signed pos b,c,r,s,t,loc,by omega,by omega,by omega,Ax,Bu,C⟩

#print axioms rational_signed_classes
private theorem as_rational_factor (x : Rat) (W : Nat) (a u k : Int)
    (wp : 0<W) (xd : x.den=W*W)
    (h : x.num+k*((W:Int)*(W:Int))=a*(u*u)) :
    x+(k:Rat)=(a:Rat)*(Rat.divInt u W)^2 := by
  have wz : (W:Int)≠0 := by omega
  have dz : (x.den:Int)≠0 := by exact_mod_cast x.den_nz
  have one (b : Int) : Rat.divInt b 1=(b:Rat) := by
    rw [Rat.divInt_eq_div,Rat.intCast_one,Rat.div_def,show (1:Rat)⁻¹=1 by decide +kernel,Rat.mul_one]
  calc
    x+(k:Rat)=Rat.divInt x.num x.den+Rat.divInt k 1 := by rw [Rat.num_divInt_den,one]
    _=Rat.divInt (x.num+k*x.den) x.den := by
      rw [Rat.divInt_add_divInt _ _ dz (by decide)]
      simp
    _=Rat.divInt (a*(u*u)) ((W:Int)*(W:Int)) := by rw [xd,Int.natCast_mul,h]
    _=(a:Rat)*(Rat.divInt u W)^2 := by
      rw [show (Rat.divInt u W)^2=(Rat.divInt u W)*(Rat.divInt u W) by grind,
        Rat.divInt_mul_divInt,← one a,Rat.divInt_mul_divInt,Int.one_mul]
  all_goals assumption

theorem rational_factors (x y : Rat) (curve : y^2=x*(x+2)*(x+6)) (yn : y.num≠0) :
    ∃ (a b c : Int) (p q r : Rat), admissible a b c=true ∧
      p≠0 ∧ q≠0 ∧ r≠0 ∧ x=(a:Rat)*p^2 ∧ x+2=(b:Rat)*q^2 ∧ x+6=(c:Rat)*r^2 := by
  obtain ⟨W,wp,xd,a,b,c,u,v,z,ok,up,vp,zp,A,B,C⟩ := rational_signed_classes x y curve yn
  let p := Rat.divInt u W
  let q := Rat.divInt v W
  let r := Rat.divInt z W
  have NZ (v : Int) (pos : 0<v) : Rat.divInt v (W:Int)≠0 := by
    intro H
    have e : Rat.divInt v (W:Int)=Rat.divInt 0 1 := H.trans (by decide +kernel)
    have eq := (Rat.divInt_eq_divInt_iff (by omega : (W:Int)≠0) (by decide : (1:Int)≠0)).mp e
    omega
  refine ⟨a,b,c,p,q,r,ok,NZ _ up,NZ _ vp,NZ _ zp,?_,?_,?_⟩
  · have h := as_rational_factor x W a u 0 wp xd (by simpa using A)
    simpa only [Rat.intCast_zero,Rat.add_zero] using h
  · exact as_rational_factor x W b v 2 wp xd B
  · exact as_rational_factor x W c z 6 wp xd C

#print axioms rational_factors


end StrongRudin.Quartet.Pilot0124.SignedClasses
