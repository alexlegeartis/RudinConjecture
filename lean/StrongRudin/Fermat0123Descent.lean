import StrongRudin.ShapeLift
import Lean

/-! An elementary descent for Fermat's four-square shape. We use the classical infinite descent in
[van der Poorten, §1](https://arxiv.org/abs/0712.3850). The descent and both
orientations, is kernel arithmetic and does not use an elliptic curve. -/
namespace StrongRudin.Quartet.Fermat0123

set_option maxRecDepth 4000
set_option maxHeartbeats 1800000

def Pair (A D : Nat) : Prop :=
  0 < A ∧ D % 2 = 1 ∧ Nat.Coprime A D ∧
    ∃ r s : Nat, r^2 = 4*A^2+D^2 ∧ s^2 = 16*A^2+D^2

/-- The output of the primitive Pythagorean parameterization for the
two right triangles. SW means the difference of the two squares may
have either sign. -/
structure Param (A D M : Nat) where
  u : Nat
  v : Nat
  even_u : 2 ∣ u
  odd_v : v % 2 = 1
  coprime : Nat.Coprime u v
  prod : u*v = A
  sw : ((M*u:Nat):Int)^2 - (v:Int)^2 = (D:Int) ∨
    ((M*u:Nat):Int)^2 - (v:Int)^2 = -(D:Int)

private theorem odd_of_dvd_odd {a b : Nat} (h : a ∣ b) (hb : b % 2 = 1) : a % 2 = 1 := by
  obtain ⟨k,hk⟩ := h
  have hn : a % 2 ≠ 0 := by
    intro hz
    rw [hk, Nat.mul_mod, hz] at hb
    simp at hb
  omega

private theorem odd_mul {a b : Nat} (ha : a%2=1) (hb : b%2=1) : (a*b)%2=1 := by
  rw [Nat.mul_mod,ha,hb]

/-- If two relatively prime positive products are equal, four gcds
refine them with the required coprimality. Only the coprimalities
actually needed by the descent are returned. -/
private theorem refine_pair_products {A u v U V : Nat}
    (hA : 0 < A) (hi : u*v=A) (hj : U*V=A)
    (hiC : Nat.Coprime u v) (hjC : Nat.Coprime U V) :
    ∃ g b c d : Nat,
    0 < g ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧
    g = Nat.gcd u U ∧ b ∣ V ∧ c ∣ v ∧ d ∣ v ∧
    u = g*b ∧ v = c*d ∧ U = g*c ∧ V = b*d ∧
    A = g*b*c*d ∧ Nat.Coprime g d ∧ Nat.Coprime b c := by
  let g := Nat.gcd u U
  let b := Nat.gcd u V
  let c := Nat.gcd v U
  let d := Nat.gcd v V
  have e : u*v=U*V := hi.trans hj.symm
  have eu : g*b = u := by
    simpa only [g,b,Nat.gcd_comm u U,Nat.gcd_comm u V] using
      Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hiC e.symm
  have ev : c*d = v := by
    have h : U*V=v*u := e.symm.trans (Nat.mul_comm ..)
    simpa only [c,d,Nat.gcd_comm v U,Nat.gcd_comm v V] using
      Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hiC.symm h
  have eU : g*c = U := Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hjC e
  have eV : b*d = V := Nat.gcd_mul_gcd_of_coprime_of_mul_eq_mul hjC.symm
    (e.trans (Nat.mul_comm ..))
  have ep : A=g*b*c*d := by rw [← hi,← eu,← ev]; grind
  have hu : 0 < u := by
    by_cases h : u=0
    · simp [h] at hi
      omega
    · omega
  have hv : 0 < v := by
    by_cases h : v=0
    · simp [h] at hi
      omega
    · omega
  have hgu : g ∣ u := Nat.gcd_dvd_left .. 
  have hbV : b ∣ V := Nat.gcd_dvd_right ..
  have hcv : c ∣ v := Nat.gcd_dvd_left ..
  have hdv : d ∣ v := Nat.gcd_dvd_left ..
  have hbu : b ∣ u := Nat.gcd_dvd_left ..
  have g0 : 0 < g := by
    by_cases z : g=0
    · simp [z] at eu
      omega
    · omega
  have b0 : 0 < b := by
    by_cases z : b=0
    · simp [z] at eu
      omega
    · omega
  have c0 : 0 < c := by
    by_cases z : c=0
    · simp [z] at ev
      omega
    · omega
  have d0 : 0 < d := by
    by_cases z : d=0
    · simp [z] at ev
      omega
    · omega
  exact ⟨g,b,c,d,g0,b0,c0,d0,rfl,hbV,hcv,hdv,eu.symm,ev.symm,eU.symm,eV.symm,
    ep,(hiC.coprime_dvd_left hgu).coprime_dvd_right hdv,
    (hiC.coprime_dvd_left hbu).coprime_dvd_right hcv⟩

/-- A difference between an even square and an odd square is always
3 modulo 4, so the two signed differences cannot be opposites. -/
private theorem even_sq_sub_odd_sq {m k : Nat} (hk : k % 2 = 1) :
    ((2*(m:Int))^2-(k:Int)^2)%4=3 := by
  have e : (k:Int)=2*((k/2:Nat):Int)+1 := by omega
  rw [e]
  have ee : (2*(m:Int))^2-(2*((k/2:Nat):Int)+1)^2 =
      4*((m:Int)^2-((k/2:Nat):Int)^2-((k/2:Nat):Int))-1 := by grind
  rw [ee]
  omega

private theorem same_sign_eq {a b d : Int} (ha : a%4=3) (hb : b%4=3)
    (h1 : a=d ∨ a= -d) (h2 : b=d ∨ b= -d) : a=b := by omega

private theorem square_mod3 {n : Nat} : n^2 % 3 = 0 ∨ n^2 % 3 = 1 := by
  have h : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rw [Nat.pow_mod]
  rcases h with e | e | e <;> rw [e] <;> decide

private theorem square_mod3_zero {n : Nat} (h : n^2 % 3=0) : n%3=0 := by
  have e : n%3=0 ∨ n%3=1 ∨ n%3=2 := by omega
  rw [Nat.pow_mod] at h
  rcases e with e | e | e <;> rw [e] at h <;> omega

/-- Remove the apparent factor 3 in gcd(S,R) by a sum-of-two-squares
residue check, not by assuming that the two sums are coprime. -/
private theorem new_sums_coprime {a d : Nat} (hco : Nat.Coprime a d) (hodd : d%2=1) :
    Nat.Coprime (4*a^2+d^2) (16*a^2+d^2) := by
  let S := 4*a^2+d^2
  have m2 : S%2=1 := by
    dsimp [S]
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod d, hodd]
    simp
  have m3' : S%3 = ((a^2)%3+(d^2)%3)%3 := by
    dsimp [S]
    rw [Nat.add_mod, Nat.mul_mod]
    have z : (4%3:Nat)=1 := by decide
    rw [z, Nat.one_mul]
    simp
  have m3 : S%3 ≠ 0 := by
    intro h
    rw [m3'] at h
    have h00 : a^2%3=0 ∧ d^2%3=0 := by
      rcases (square_mod3 (n:=a)) with ha | ha <;>
        rcases (square_mod3 (n:=d)) with hd | hd <;>
        rw [ha,hd] at h <;> simp_all
    have da := Nat.dvd_of_mod_eq_zero (square_mod3_zero h00.1)
    have dd := Nat.dvd_of_mod_eq_zero (square_mod3_zero h00.2)
    have ee := (Nat.gcd_eq_one_iff.mp hco.gcd_eq_one) 3 da dd
    omega
  have co2 : Nat.Coprime S 2 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec, m2]
    exact Nat.gcd_one_left _
  have co3 : Nat.Coprime S 3 := by
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, Nat.gcd_rec]
    have ms : S%3=1 ∨ S%3=2 := by omega
    rcases ms with h | h <;> rw [h] <;> decide
  have co12 : Nat.Coprime S 12 := (co2.pow_right 2).mul_right co3
  have coa : Nat.Coprime S (a^2) := by
    dsimp [S]
    rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_mul_right_add_left]
    exact (hco.symm.pow 2 2).gcd_eq_one
  have cof := co12.mul_right coa
  change Nat.Coprime S (16*a^2+d^2)
  rw [show 16*a^2+d^2=12*a^2+S by dsimp [S]; grind]
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_self_right]
  exact cof.gcd_eq_one

private theorem square_pair_from_equality {b c S R : Nat}
    (hb : 0 < b) (hbc : Nat.Coprime b c) (hSR : Nat.Coprime S R)
    (h : b^2*S=c^2*R) : S=c^2 ∧ R=b^2 := by
  have hd : b^2 ∣ R := (hbc.pow 2 2).dvd_of_dvd_mul_left (by
    rw [← h]; exact Nat.dvd_mul_right ..)
  obtain ⟨k, hk⟩ := hd
  have hh : b^2*S=b^2*(c^2*k) := h.trans (by rw [hk]; grind)
  have hs : S=c^2*k := Nat.mul_left_cancel (Nat.pow_pos hb) hh
  have dS : k ∣ S := by rw [hs]; exact Nat.dvd_mul_left ..
  have dR : k ∣ R := by rw [hk]; exact Nat.dvd_mul_left ..
  have k1 := Nat.gcd_eq_one_iff.mp hSR.gcd_eq_one k dS dR
  subst k
  exact ⟨by simpa only [Nat.mul_one] using hs, by simpa only [Nat.mul_one] using hk⟩

/-- The genuine strict descent once the two primitive triples have
been parameterized; factor refinement, sign and gcd are internal. -/
theorem descend_from_param {A D : Nat} (hA : 0 < A)
    (p : Param A D 1) (q : Param A D 2) : ∃ a d : Nat, a<A ∧ Pair a d := by
  obtain ⟨g,b,c,d,hg,hb,hc,hd,eg,hbV,hcv,hdv,eu,ev,eU,eV,eA,hgd,hbc⟩ :=
    refine_pair_products hA p.prod q.prod p.coprime q.coprime
  have eg2 : 2 ∣ g := by rw [eg]; exact Nat.dvd_gcd p.even_u q.even_u
  obtain ⟨a,ea⟩ := eg2
  have ha : 0 < a := by omega
  have had : Nat.Coprime a d := hgd.coprime_dvd_left ⟨2,by omega⟩
  have ob := odd_of_dvd_odd hbV q.odd_v
  have oc := odd_of_dvd_odd hcv p.odd_v
  have od := odd_of_dvd_odd hdv p.odd_v
  have Aexp : A=a*(2*b*c*d) := by rw [eA,ea]; grind
  have alt : a<A := by
    rw [Aexp, Nat.lt_mul_iff_one_lt_right ha]
    have hprod : 0 < b*c*d := Nat.mul_pos (Nat.mul_pos hb hc) hd
    have ee : 2*b*c*d = 2*(b*c*d) := by grind
    omega
  let L : Int := (2*(a:Int)*b)^2-((c*d:Nat):Int)^2
  let R : Int := (4*(a:Int)*c)^2-((b*d:Nat):Int)^2
  have hL : L%4=3 := by
    have e : L=(2*((a*b:Nat):Int))^2-((c*d:Nat):Int)^2 := by
      dsimp only [L]
      rw [Int.natCast_mul]
      grind
    rw [e]
    exact even_sq_sub_odd_sq (odd_mul oc od)
  have hR : R%4=3 := by
    have e : R=(2*((2*a*c:Nat):Int))^2-((b*d:Nat):Int)^2 := by
      dsimp only [R]
      simp only [Int.natCast_mul]
      grind
    rw [e]
    exact even_sq_sub_odd_sq (odd_mul ob od)
  have signL : L=(D:Int) ∨ L= -(D:Int) := by
    have e : ((1*p.u:Nat):Int)^2-(p.v:Int)^2=L := by
      rw [eu,ev,ea]
      dsimp only [L]
      simp only [Int.natCast_mul]
      grind
    simpa only [e] using p.sw
  have signR : R=(D:Int) ∨ R= -(D:Int) := by
    have e : ((2*q.u:Nat):Int)^2-(q.v:Int)^2=R := by
      rw [eU,eV,ea]
      dsimp only [R]
      simp only [Int.natCast_mul]
      grind
    simpa only [e] using q.sw
  have LR := same_sign_eq hL hR signL signR
  have cross : b^2*(4*a^2+d^2)=c^2*(16*a^2+d^2) := by
    apply Int.natCast_inj.mp
    simp only [Int.natCast_pow,Int.natCast_add,Int.natCast_mul]
    dsimp only [L,R] at LR
    simp only [Int.natCast_mul] at LR
    grind
  obtain ⟨h1,h2⟩ := square_pair_from_equality hb hbc (new_sums_coprime had od) cross
  exact ⟨a,d,alt,ha,od,had,c,b,h1.symm,h2.symm⟩

/-- Strong induction needs only the two Pythagorean parameter witnesses,
never the converse construction of four squares. -/
theorem no_pair_of_param
    (param : ∀ A D : Nat, Pair A D → Nonempty (Param A D 1 × Param A D 2)) :
    ∀ A D : Nat, ¬Pair A D := by
  intro A
  induction A using Nat.strongRecOn with
  | ind A IH =>
    intro D hp
    obtain ⟨⟨p,q⟩⟩ := param A D hp
    obtain ⟨a,d,ha,hs⟩ := descend_from_param hp.1 p q
    exact IH a ha d hs

/-- A relatively prime factor of a positive square is a square. This
uses gcd divisibility in Lean core rather than unique factorization. -/
private theorem square_factor {a b z : Nat} (hc : Nat.Coprime a b)
    (e : a*b=z*z) : a=(Nat.gcd a z)^2 := by
  let w := Nat.gcd a z
  have aDiv : a ∣ z*z := by rw [← e]; exact Nat.dvd_mul_right ..
  have left : a ∣ w*w := by
    have h := Nat.gcd_mul_right_dvd_mul_gcd a z z
    rwa [Nat.gcd_eq_left aDiv] at h
  have wb : Nat.Coprime (w*w) b :=
    (hc.coprime_dvd_left (Nat.gcd_dvd_left ..)).mul_left
      (hc.coprime_dvd_left (Nat.gcd_dvd_left ..))
  have win : w*w ∣ z*z := Nat.mul_dvd_mul (Nat.gcd_dvd_right ..) (Nat.gcd_dvd_right ..)
  have right : w*w ∣ a := wb.dvd_of_dvd_mul_right (e ▸ win)
  have eq := Nat.dvd_antisymm left right
  simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using eq

private theorem sq_even_iff {q : Nat} : q^2%2=q%2 := by
  rw [Nat.pow_mod]
  have e : q%2=0 ∨ q%2=1 := by omega
  rcases e with e | e <;> rw [e] <;> decide

/-- Primitive parameterization from two coprime factors (z+D)/2
and (z-D)/2. The odd leg D may have either signed representation. -/
private theorem param_one {A D Z : Nat} (hA : 0 < A) (hD : D%2=1)
    (hco : Nat.Coprime A D) (he : Z^2=4*A^2+D^2) :
    Nonempty (Param A D 1) := by
  have AZ : 0 < A^2 := Nat.pow_pos hA
  have hDZ : D < Z := by
    by_cases hl : Z ≤ D
    · have l := Nat.pow_le_pow_left hl 2
      omega
    · omega
  have Zodd : Z%2=1 := by
    have rhs : (4*A^2+D^2)%2=1 := by
      rw [Nat.add_mod,Nat.mul_mod,sq_even_iff (q:=D),hD]
      simp
    rw [← sq_even_iff,he,rhs]
  let p := (Z+D)/2
  let q := (Z-D)/2
  have psq : p+q=Z := by dsimp only [p,q]; omega
  have pdq : q+D=p := by dsimp only [p,q]; omega
  have eprod : p*q=A^2 := by grind
  have hcop : Nat.Coprime p q := by
    apply Nat.gcd_eq_one_iff.mpr
    intro g gp gq
    have gD : g ∣ D := by
      have e := Nat.dvd_sub gp gq
      rw [show p-q=D by omega] at e
      exact e
    have gA : g ∣ A^2 := by rw [← eprod]; exact Nat.dvd_mul_right_of_dvd gp _
    exact Nat.gcd_eq_one_iff.mp (hco.pow_left 2).gcd_eq_one g gA gD
  let r := Nat.gcd p A
  let s := Nat.gcd q A
  have ex : p*q=A*A := by simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul] using eprod
  have er : p=r^2 := square_factor hcop ex
  have es : q=s^2 := square_factor hcop.symm ((Nat.mul_comm ..).trans ex)
  have prod : r*s=A := (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp (by grind)
  have rd : r ∣ p := Nat.gcd_dvd_left ..
  have sd : s ∣ q := Nat.gcd_dvd_left ..
  have hrs : Nat.Coprime r s := (hcop.coprime_dvd_left rd).coprime_dvd_right sd
  have modP : p%2=r%2 := er ▸ (sq_even_iff (q:=r))
  have modQ : q%2=s%2 := es ▸ (sq_even_iff (q:=s))
  have sdif : (r:Int)^2-(s:Int)^2=(D:Int) := by
    have E : ((q+D:Nat):Int)=(p:Int) := congrArg Int.ofNat pdq
    change ((q+D:Nat):Int)=(p:Int) at E
    rw [Int.natCast_add,er,es,Int.natCast_pow,Int.natCast_pow] at E
    omega
  by_cases re : r%2=0
  · have so : s%2=1 := by omega
    refine ⟨⟨r,s,Nat.dvd_of_mod_eq_zero re,so,hrs,prod,Or.inl ?_⟩⟩
    simpa only [Nat.one_mul] using sdif
  · have ro : r%2=1 := by omega
    have se : s%2=0 := by omega
    refine ⟨⟨s,r,Nat.dvd_of_mod_eq_zero se,ro,hrs.symm,by rw [Nat.mul_comm,prod],Or.inr ?_⟩⟩
    simp only [Nat.one_mul]
    omega

private theorem odd_square_mod8 {n : Nat} (h : n%2=1) : n^2%8=1 := by
  have hs : n%8=1 ∨ n%8=3 ∨ n%8=5 ∨ n%8=7 := by omega
  rw [Nat.pow_mod]
  rcases hs with h | h | h | h <;> rw [h] <;> decide

private theorem all_square_mod8 (n : Nat) : n^2%8=0 ∨ n^2%8=1 ∨ n^2%8=4 := by
  have hs : n%8=0 ∨ n%8=1 ∨ n%8=2 ∨ n%8=3 ∨ n%8=4 ∨ n%8=5 ∨ n%8=6 ∨ n%8=7 := by omega
  rw [Nat.pow_mod]
  rcases hs with h | h | h | h | h | h | h | h <;> rw [h] <;> decide

private theorem even_A_of_first_square {A D Z : Nat} (hD : D%2=1)
    (he : Z^2=4*A^2+D^2) : A%2=0 := by
  by_cases e : A%2=0
  · exact e
  · have ao : A%2=1 := by omega
    have ee : (4*A^2+D^2)%8=5 := by
      rw [Nat.add_mod,Nat.mul_mod,odd_square_mod8 ao,odd_square_mod8 hD]
    have zz := all_square_mod8 Z
    rw [he,ee] at zz
    omega

private theorem coprime_two_from_odd {D : Nat} (hD : D%2=1) : Nat.Coprime 2 D := by
  rw [Nat.coprime_iff_gcd_eq_one,Nat.gcd_rec,hD]
  decide

/-- Both Pythagorean parameterizations required by the strict smaller
pair step. The first even parameter has one factor of 2 removed in
the second triangle, since its even leg is 4A rather than 2A. -/
theorem actual_param {A D : Nat} (hp : Pair A D) :
    Nonempty (Param A D 1 × Param A D 2) := by
  obtain ⟨hA,hD,hco,r,s,er,es⟩ := hp
  obtain ⟨p⟩ := param_one hA hD hco er
  have h2A : 0 < 2*A := Nat.mul_pos (by decide) hA
  have hcop : Nat.Coprime (2*A) D := (coprime_two_from_odd hD).mul_left hco
  have eq : s^2=4*(2*A)^2+D^2 := by rw [es]; grind
  obtain ⟨q⟩ := param_one h2A hD hcop eq
  obtain ⟨u,hu⟩ := q.even_u
  have uu : u*q.v=A := by
    have e := q.prod
    rw [hu] at e
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    rw [← Nat.mul_assoc,e]
  have eu : 2 ∣ u := by
    have m := congrArg (fun x : Nat => x%2) uu
    rw [Nat.mul_mod,q.odd_v, Nat.mul_one, Nat.mod_mod, even_A_of_first_square hD er] at m
    exact Nat.dvd_of_mod_eq_zero m
  have uc : Nat.Coprime u q.v := q.coprime.coprime_dvd_left ⟨2,by rw [hu,Nat.mul_comm]⟩
  have sw : ((2*u:Nat):Int)^2-(q.v:Int)^2=(D:Int) ∨
      ((2*u:Nat):Int)^2-(q.v:Int)^2= -(D:Int) := by
    have e := q.sw
    rw [Nat.one_mul,hu] at e
    exact e
  exact ⟨(p,⟨u,q.v,eu,q.odd_v,uc,uu,sw⟩)⟩

/-- No positive coprime pair with odd second entry can make both
D²+4A² and D²+16A² squares. All of the descent is core-checked. -/
theorem no_pair (A D : Nat) : ¬ Pair A D :=
  no_pair_of_param (fun _ _ => actual_param) A D

private theorem sq_mod4 (n : Nat) : n^2%4=0 ∨ n^2%4=1 := by
  have h : n%4=0 ∨ n%4=1 ∨ n%4=2 ∨ n%4=3 := by omega
  rw [Nat.pow_mod]
  rcases h with h | h | h | h <;> rw [h] <;> decide

/-- In an integral square progression of length at least three, the
common difference is divisible by 4. -/
theorem four_dvd_step {A step r s t : Nat}
    (er : r^2=A) (es : s^2=A+step) (et : t^2=A+2*step) : 4 ∣ step := by
  have v0 := sq_mod4 r
  have v1 := sq_mod4 s
  have v2 := sq_mod4 t
  rw [er] at v0
  rw [es] at v1
  rw [et] at v2
  exact Nat.dvd_of_mod_eq_zero (by omega)

private theorem sq_components {A D Z : Nat} (eq : Z^2=4*A^2+D^2) (p : Param A D 1) :
    Z=p.u^2+p.v^2 := by
  have ep := p.prod
  have eql : (Z:Int)^2=4*(A:Int)^2+(D:Int)^2 := by
    have e := congrArg (fun n : Nat => (n:Int)) eq
    simpa only [Int.natCast_add,Int.natCast_mul,Int.natCast_pow,Int.cast_ofNat_Int] using e
  have epl : (p.u:Int)*(p.v:Int)=(A:Int) := by
    have e := congrArg (fun n : Nat => (n:Int)) ep
    simpa only [Int.natCast_mul] using e
  have es : ((p.u:Int)^2-(p.v:Int)^2)^2=(D:Int)^2 := by
    have e := p.sw
    rw [Nat.one_mul] at e
    rcases e with e | e <;> rw [e] <;> grind
  apply (Nat.pow_left_inj (by decide : 2≠0)).mp
  apply Int.natCast_inj.mp
  simp only [Int.natCast_pow,Int.natCast_add]
  grind

/-- No four increasing square terms in a primitive integer
progression. Derives the starting pair for van der Poorten's descent
from a genuine progression, with the two possible orientations
handled outside by reversing a negative step. -/
theorem no_primitive_ap {A step r s t k : Nat} (hs : 0 < step) (co : Nat.Coprime A step)
    (e0 : r^2=A) (e1 : s^2=A+step) (e2 : t^2=A+2*step) (e3 : k^2=A+3*step) : False := by
  obtain ⟨n, hn⟩ := four_dvd_step e0 e1 e2
  have npos : 0 < n := by omega
  have anod : A%2=1 := by
    by_cases e : A%2=0
    · have aD : 2 ∣ A := Nat.dvd_of_mod_eq_zero e
      have dD : 2 ∣ step := Nat.dvd_of_mod_eq_zero (by omega)
      have absurd := Nat.gcd_eq_one_iff.mp co.gcd_eq_one 2 aD dD
      omega
    · omega
  have root_odd (v i : Nat) (e : v^2=A+i*step) : v%2=1 := by
    have m : (A+i*step)%2=1 := by
      have hstep : step%2=0 := by omega
      rw [Nat.add_mod,Nat.mul_mod,anod,hstep]
      simp
    rw [← sq_even_iff,e,m]
  have nd : n ∣ step := ⟨4,by rw [hn,Nat.mul_comm]⟩
  have coAn := co.coprime_dvd_right nd
  have root_coprime (v i : Nat) (e : v^2=A+i*step) : Nat.Coprime v n := by
    have ec : Nat.Coprime (v^2) n := by
      rw [e,hn,← Nat.mul_assoc,Nat.coprime_iff_gcd_eq_one,Nat.gcd_add_mul_right_left]
      exact coAn.gcd_eq_one
    exact ec.coprime_dvd_left ⟨v,by grind⟩
  have ro := root_odd r 0 (by simpa using e0)
  have so := root_odd s 1 (by simpa using e1)
  have to := root_odd t 2 e2
  have ko := root_odd k 3 e3
  have rn := root_coprime r 0 (by simpa using e0)
  have sn := root_coprime s 1 (by simpa using e1)
  have tn := root_coprime t 2 e2
  have kn := root_coprime k 3 e3
  let x := A+6*n
  let W := A^2+12*n*A+16*n^2
  let y := r*s*t*k
  have yod : y%2=1 := odd_mul (odd_mul (odd_mul ro so) to) ko
  have ycop : Nat.Coprime y n := ((rn.mul_left sn).mul_left tn).mul_left kn
  have Dcop : Nat.Coprime (8*n^2) y :=
    ((coprime_two_from_odd yod).pow_left 3).mul_left (ycop.symm.pow_left 2)
  have from_ap : W^2=4*(8*n^2)^2+y^2 := by
    have py : y^2=r^2*s^2*t^2*k^2 := by dsimp only [y]; grind
    rw [py,e0,e1,e2,e3,hn]
    dsimp only [W]
    grind
  have pos_leg : 0 < 8*n^2 := Nat.mul_pos (by decide) (Nat.pow_pos npos)
  obtain ⟨p⟩ := param_one pos_leg yod Dcop from_ap
  obtain ⟨u,hu⟩ := p.even_u
  have euv : u*p.v=4*n^2 := by
    have B := p.prod
    rw [hu] at B
    apply Nat.mul_left_cancel (by decide : 0 < 2)
    rw [← Nat.mul_assoc,B]
    grind
  have euvsq : u*p.v=(2*n)*(2*n) := by rw [euv]; grind
  have even_u : u%2=0 := by
    have e := congrArg (fun a : Nat => a%2) euv
    rw [Nat.mul_mod,p.odd_v,Nat.mul_one,Nat.mod_mod] at e
    have e0 : (4*n^2)%2=0 := by omega
    exact e.trans e0
  have cuv : Nat.Coprime u p.v := p.coprime.coprime_dvd_left ⟨2,by rw [hu,Nat.mul_comm]⟩
  let R := Nat.gcd u (2*n)
  let D := Nat.gcd p.v (2*n)
  have eur : u=R^2 := square_factor cuv euvsq
  have eDd : p.v=D^2 := square_factor cuv.symm ((Nat.mul_comm ..).trans euvsq)
  have R2 : 2 ∣ R := by
    have e := even_u
    rw [eur,sq_even_iff] at e
    exact Nat.dvd_of_mod_eq_zero e
  obtain ⟨a,ea⟩ := R2
  have eua : u=4*a^2 := by rw [eur,ea]; grind
  have ua : 0 < u := by
    by_cases h : u=0
    · have en : 0 < n^2 := Nat.pow_pos npos
      simp [h] at euv
      omega
    · omega
  have ha : 0 < a := by
    by_cases h : a=0
    · simp [h] at eua
      omega
    · omega
  have Dod : D%2=1 := by
    have h := p.odd_v
    rw [eDd,sq_even_iff] at h
    exact h
  have caD : Nat.Coprime a D := by
    have ac : a ∣ u := ⟨4*a,by rw [eua]; grind⟩
    have Dc : D ∣ p.v := Nat.gcd_dvd_left ..
    exact (cuv.coprime_dvd_left ac).coprime_dvd_right Dc
  have hw : W=(2*u)^2+p.v^2 := by rw [← hu]; exact sq_components from_ap p
  have eqx : x^2=(u+p.v)*(4*u+p.v) := by
    dsimp only [x]
    have y : (A+6*n)^2=W+20*n^2 := by dsimp only [W]; grind
    rw [y,hw]
    grind
  have SqProduct : (4*a^2+D^2)*(16*a^2+D^2)=x*x := by
    rw [eua,eDd] at eqx
    grind
  have coSR := new_sums_coprime caD Dod
  have SS := square_factor coSR SqProduct
  have RR := square_factor coSR.symm ((Nat.mul_comm ..).trans SqProduct)
  exact no_pair a D ⟨ha,Dod,caD,_,_,SS.symm,RR.symm⟩

/-- Fermat's obstruction for arbitrary nonnegative starts and strictly
positive integer steps. If not primitive, strip exactly the common
squared gcd and recurse on the positive step. -/
theorem no_nat_ap : ∀ step A r s t k : Nat, 0 < step →
    r^2=A → s^2=A+step → t^2=A+2*step → k^2=A+3*step → False := by
  intro step
  induction step using Nat.strongRecOn with
  | ind S IH =>
    intro A r s t k hs e0 e1 e2 e3
    by_cases co : Nat.Coprime A S
    · exact no_primitive_ap hs co e0 e1 e2 e3
    let g := Nat.gcd r s
    have gg : g^2=Nat.gcd A S := by
      rw [← Nat.pow_gcd_pow, e0,e1,Nat.gcd_self_add_right]
    have gpos : 0 < g^2 := gg ▸ Nat.gcd_pos_of_pos_right A hs
    have g1 : 1 < g^2 := by
      have ne1 : g^2≠1 := fun e => co (gg.symm.trans e)
      omega
    have dA : g^2 ∣ A := gg ▸ Nat.gcd_dvd_left A S
    have dS : g^2 ∣ S := gg ▸ Nat.gcd_dvd_right A S
    obtain ⟨A',hA'⟩ := dA
    obtain ⟨S',hS'⟩ := dS
    have smallS : 0 < S' := by
      by_cases hz : S'=0
      · simp [hz] at hS'
        omega
      · omega
    have smaller : S'<S := by
      rw [hS', Nat.lt_mul_iff_one_lt_left smallS]
      exact g1
    have scaled_root (R i : Nat) (e : R^2=A+i*S) : ∃ R' : Nat, R'^2=A'+i*S' := by
      have ds : g^2 ∣ R^2 := by
        rw [e]
        exact Nat.dvd_add (gg ▸ Nat.gcd_dvd_left A S)
          (Nat.dvd_mul_left_of_dvd (gg ▸ Nat.gcd_dvd_right A S) i)
      obtain ⟨R',hR'⟩ := (Nat.pow_dvd_pow_iff (by decide : 2≠0)).mp ds
      refine ⟨R',Nat.mul_left_cancel gpos ?_⟩
      rw [hR',hA',hS'] at e
      grind
    obtain ⟨r',rE⟩ := scaled_root r 0 (by simpa using e0)
    obtain ⟨s',sE⟩ := scaled_root s 1 (by simpa using e1)
    obtain ⟨t',tE⟩ := scaled_root t 2 e2
    obtain ⟨k',kE⟩ := scaled_root k 3 e3
    exact IH S' smaller A' r' s' t' k' smallS (by simpa using rE)
      (by simpa using sE) tE kE

private theorem no_positive_int_ap {A S r s t k : Int} (hs : 0 < S)
    (e0 : r^2=A) (e1 : s^2=A+S) (e2 : t^2=A+2*S) (e3 : k^2=A+3*S) : False := by
  have ha : 0 ≤ A := e0 ▸ Int.sq_nonneg r
  have hsN : 0 < S.toNat := by omega
  have hA := Int.toNat_of_nonneg ha
  have hS := Int.toNat_of_nonneg (show 0 ≤ S by omega)
  have toNatRoot (R : Int) (i : Nat) (e : R^2=A+(i:Int)*S) :
      R.natAbs^2=A.toNat+i*S.toNat := by
    apply Int.natCast_inj.mp
    rw [Int.natCast_pow,Int.natAbs_pow_two,Int.natCast_add,Int.natCast_mul,hA,hS,e]
  exact no_nat_ap S.toNat A.toNat r.natAbs s.natAbs t.natAbs k.natAbs hsN
    (by simpa using toNatRoot r 0 (by simpa using e0))
    (by simpa using toNatRoot s 1 (by simpa using e1))
    (toNatRoot t 2 e2) (toNatRoot k 3 e3)

/-- No four integer squares in a nonconstant progression, allowing
arbitrary signed roots, step and start. Negative steps are reversed. -/
theorem no_int_ap {A S r s t k : Int} (hs : S≠0)
    (e0 : r^2=A) (e1 : s^2=A+S) (e2 : t^2=A+2*S) (e3 : k^2=A+3*S) : False := by
  by_cases h : 0 < S
  · exact no_positive_int_ap h e0 e1 e2 e3
  · exact no_positive_int_ap (A:=A+3*S) (S:=-S) (by omega)
      e3 (show t^2=A+3*S+(-S) by omega)
      (show s^2=A+3*S+2*(-S) by omega)
      (show r^2=A+3*S+3*(-S) by omega)

/-- The normalized shape (0,1,2,3) is forbidden for every nonzero
underlying step, all positive integer dilations and both orientations. -/
theorem forbid_scaled_0123 {A q ρ η r s t k : Int}
    (hq : q ≠ 0) (hρ : 0 < ρ) (hη : η=1 ∨ η= -1)
    (e0 : r^2=A)
    (e1 : s^2=A+η*ρ*q) (e2 : t^2=A+2*(η*ρ*q)) (e3 : k^2=A+3*(η*ρ*q)) : False := by
  have η0 : η≠0 := by omega
  have ρ0 : ρ≠0 := by omega
  exact no_int_ap (Int.mul_ne_zero (Int.mul_ne_zero η0 ρ0) hq) e0 e1 e2 e3

/-- Connector from actual signed indices in an arithmetic progression.
The interface is just square witnesses, so the repository's
squareIndices membership lemma can feed it without any new import. -/
theorem forbid_actual_0123 {a q ρ η j0 j1 j2 j3 : Int}
    (hq : q ≠ 0) (hρ : 0 < ρ) (hη : η=1 ∨ η= -1)
    (hj1 : j1=j0+η*ρ) (hj2 : j2=j0+2*(η*ρ)) (hj3 : j3=j0+3*(η*ρ))
    (s0 : ∃ r : Int, r^2=a+q*j0) (s1 : ∃ r : Int, r^2=a+q*j1)
    (s2 : ∃ r : Int, r^2=a+q*j2) (s3 : ∃ r : Int, r^2=a+q*j3) : False := by
  obtain ⟨r,e0⟩ := s0
  obtain ⟨s,e1⟩ := s1
  obtain ⟨t,e2⟩ := s2
  obtain ⟨k,e3⟩ := s3
  exact forbid_scaled_0123 hq hρ hη e0 (by rw [e1,hj1]; grind)
    (by rw [e2,hj2]; grind) (by rw [e3,hj3]; grind)

end StrongRudin.Quartet.Fermat0123

#print axioms StrongRudin.Quartet.Fermat0123.descend_from_param
#print axioms StrongRudin.Quartet.Fermat0123.no_pair_of_param

#print axioms StrongRudin.Quartet.Fermat0123.actual_param
#print axioms StrongRudin.Quartet.Fermat0123.no_pair
#print axioms StrongRudin.Quartet.Fermat0123.no_primitive_ap
#print axioms StrongRudin.Quartet.Fermat0123.no_nat_ap
#print axioms StrongRudin.Quartet.Fermat0123.no_int_ap
#print axioms StrongRudin.Quartet.Fermat0123.forbid_scaled_0123
#print axioms StrongRudin.Quartet.Fermat0123.forbid_actual_0123

namespace StrongRudin.Search.Fermat0123

/-- Only this exact normalized key is cleared; every other key remains open.
This is a separate conservative table, not the exported production table. -/
def keep : Shape → Bool
  | (b,c,d) => !(decide (b = 1) && decide (c = 2) && decide (d = 3))

def Live (a q : Int) (i j k l : Nat) : Prop :=
  (∃ r : Int, r^2 = a+q*(i:Int)) ∧ (∃ s : Int, s^2 = a+q*(j:Int)) ∧
  (∃ t : Int, t^2 = a+q*(k:Int)) ∧ (∃ u : Int, u^2 = a+q*(l:Int))

theorem impossible {a q : Int} (hq : q ≠ 0) (x g : Nat) (hg : 0 < g) :
    ¬Live a q x (x+g*1) (x+g*2) (x+g*3) := by
  rintro ⟨s0,s1,s2,s3⟩
  apply StrongRudin.Quartet.Fermat0123.forbid_actual_0123
    (ρ := (g:Int)) (η := 1) hq (by omega) (Or.inl rfl) _ _ _ s0 s1 s2 s3
  all_goals simp [Int.natCast_add,Int.natCast_mul,Int.mul_comm]

theorem rows_safe {a q : Int} (hq : q ≠ 0) (M : Nat)
    {i j k l : Nat} (ij : i < j) (jl : j < l) (kl : k < l)
    (ik : i < k) (bd : l ≤ M) (live : Live a q i j k l) :
    ((rowsFromKeys keep M) (j-i) (k-i)).testBit (l-i) = true := by
  apply good_quartet_kept (last := M) _ ij jl kl ik bd live
  intro B C D x g hg _ hclear
  have h : B=1 ∧ C=2 ∧ D=3 := by simpa [keep,Bool.and_eq_true,and_assoc] using hclear
  obtain ⟨rfl,rfl,rfl⟩ := h
  exact ⟨impossible hq x g hg,impossible hq x g hg⟩

end StrongRudin.Search.Fermat0123

#print axioms StrongRudin.Search.Fermat0123.rows_safe
