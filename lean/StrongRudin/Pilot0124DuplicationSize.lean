import StrongRudin.Pilot0124DuplicationGcd
namespace StrongRudin.Quartet.Pilot0124.DuplicationGcd

private theorem mulAbs {x y : Int} {a b : Nat}
    (hx : x.natAbs≤a) (hy : y.natAbs≤b) :
    (x*y).natAbs≤a*b := by
  rw [Int.natAbs_mul]
  exact Nat.mul_le_mul hx hy

private theorem addAbs {x y : Int} {a b : Nat}
    (hx : x.natAbs≤a) (hy : y.natAbs≤b) :
    (x+y).natAbs≤a+b :=
  Nat.le_trans (Int.natAbs_add_le x y) (Nat.add_le_add hx hy)

private theorem subAbs {x y : Int} {a b : Nat}
    (hx : x.natAbs≤a) (hy : y.natAbs≤b) :
    (x-y).natAbs≤a+b :=
  Nat.le_trans (Int.natAbs_sub_le x y) (Nat.add_le_add hx hy)

private theorem mon {x z c : Int} {H i j : Nat}
    (hx : x.natAbs≤H) (hz : z.natAbs≤H) (hij : i+j=3) :
    (c*x^i*z^j).natAbs≤c.natAbs*H^3 := by
  rw [Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow,
    Nat.mul_assoc,←hij,Nat.pow_add]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.pow_le_pow_left hx i) (Nat.pow_le_pow_left hz j))

private theorem monX {x c : Int} {H : Nat} (hx : x.natAbs≤H) :
    (c*x^3).natAbs≤c.natAbs*H^3 :=
  mulAbs (Nat.le_refl _) (by rw [Int.natAbs_pow]; exact Nat.pow_le_pow_left hx 3)

private theorem coeff_z {x z : Int} {H : Nat} (hx : x.natAbs≤H) (hz : z.natAbs≤H) :
    (-12*x^2*z-64*x*z^2+64*z^3).natAbs +
      (3*x^3-8*x^2*z-60*x*z^2+192*z^3).natAbs ≤ 403*H^3 := by
  have m (c : Int) (i j : Nat) (e : i+j=3) := mon (c:=c) hx hz e
  have at₁ : (-12*x^2*z-64*x*z^2+64*z^3).natAbs ≤ 140*H^3 := by
    have p := addAbs (subAbs (m (-12) 2 1 rfl) (m 64 1 2 rfl)) (monX (c:=64) hz)
    rw [Int.pow_one,Int.pow_one] at p
    simp only [show (-12:Int).natAbs=12 by decide, show (64:Int).natAbs=64 by decide] at p
    omega
  have at₂ : (3*x^3-8*x^2*z-60*x*z^2+192*z^3).natAbs ≤ 263*H^3 := by
    have p := addAbs (subAbs (subAbs (monX (c:=3) hx) (m 8 2 1 rfl))
      (m 60 1 2 rfl)) (monX (c:=192) hz)
    rw [Int.pow_one,Int.pow_one] at p
    simp only [show (3:Int).natAbs=3 by decide, show (8:Int).natAbs=8 by decide, show (60:Int).natAbs=60 by decide, show (192:Int).natAbs=192 by decide] at p
    omega
  omega

private theorem coeff_x {x z : Int} {H : Nat} (hx : x.natAbs≤H) (hz : z.natAbs≤H) :
    (-108*z^2*x-48*z*x^2+4*x^3).natAbs +
      (324*z^3-72*z^2*x-45*z*x^2+12*x^3).natAbs ≤ 613*H^3 := by
  have m (c : Int) (i j : Nat) (e : i+j=3) := mon (c:=c) hz hx e
  have at₁ : (-108*z^2*x-48*z*x^2+4*x^3).natAbs ≤ 160*H^3 := by
    have p := addAbs (subAbs (m (-108) 2 1 rfl) (m 48 1 2 rfl)) (monX (c:=4) hx)
    rw [Int.pow_one,Int.pow_one] at p
    simp only [show (-108:Int).natAbs=108 by decide, show (48:Int).natAbs=48 by decide, show (4:Int).natAbs=4 by decide] at p
    omega
  have at₂ : (324*z^3-72*z^2*x-45*z*x^2+12*x^3).natAbs ≤ 453*H^3 := by
    have p := addAbs (subAbs (subAbs (monX (c:=324) hz) (m 72 2 1 rfl))
      (m 45 1 2 rfl)) (monX (c:=12) hx)
    rw [Int.pow_one,Int.pow_one] at p
    simp only [show (324:Int).natAbs=324 by decide, show (72:Int).natAbs=72 by decide, show (45:Int).natAbs=45 by decide, show (12:Int).natAbs=12 by decide] at p
    omega
  omega

private theorem identity_size {a b F G : Int} {M : Nat}
    (hF : F.natAbs≤M) (hG : G.natAbs≤M) :
    (a*F+b*G).natAbs≤(a.natAbs+b.natAbs)*M := by
  rw [Nat.add_mul]
  exact addAbs (mulAbs (Nat.le_refl _) hF) (mulAbs (Nat.le_refl _) hG)

/-- An explicit two-sided projective size estimate before cancelling
common coordinate factors. The lower bound is uniform in both signs. -/
theorem duplication_raw_size (x z : Int) :
    let H := max x.natAbs z.natAbs
    let M := max (top x z).natAbs (bot x z).natAbs
    H^4 ≤ 256*M ∧ M ≤ 169*H^4 := by
  let H := max x.natAbs z.natAbs
  let M := max (top x z).natAbs (bot x z).natAbs
  have hx : x.natAbs≤H := Nat.le_max_left _ _
  have hz : z.natAbs≤H := Nat.le_max_right _ _
  have hF : (top x z).natAbs≤M := Nat.le_max_left _ _
  have hG : (bot x z).natAbs≤M := Nat.le_max_right _ _
  change H^4≤256*M ∧ M≤169*H^4
  constructor
  · by_cases h0 : H=0
    · simp [h0]
    have Hp : 0<H^3 := Nat.pow_pos (Nat.pos_of_ne_zero h0)
    have ex : x.natAbs=H ∨ z.natAbs=H := by
      unfold H
      rw [Nat.max_def]
      split <;> simp
    rcases ex with e|e
    · have s : (4*x^7 : Int).natAbs≤613*H^3*M := by
        rw [←denominator_bound_x]
        exact Nat.le_trans (identity_size hF hG) (Nat.mul_le_mul_right _ (coeff_x hx hz))
      rw [Int.natAbs_mul,Int.natAbs_pow,e,show (7:Nat)=4+3 by decide,Nat.pow_add] at s
      have t : (4*H^4)*H^3≤(613*M)*H^3 := by
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm, show (4:Int).natAbs=4 by decide] using s
      have q := Nat.le_of_mul_le_mul_right t Hp
      omega
    · have s : (9216*z^7 : Int).natAbs≤403*H^3*M := by
        rw [←denominator_bound_z]
        exact Nat.le_trans (identity_size hF hG) (Nat.mul_le_mul_right _ (coeff_z hx hz))
      rw [Int.natAbs_mul,Int.natAbs_pow,e,show (7:Nat)=4+3 by decide,Nat.pow_add] at s
      have t : (9216*H^4)*H^3≤(403*M)*H^3 := by
        simpa only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm, show (9216:Int).natAbs=9216 by decide] using s
      have q := Nat.le_of_mul_le_mul_right t Hp
      omega
  · apply Nat.max_le.mpr
    constructor
    · unfold top
      rw [Int.natAbs_pow]
      have t := subAbs (mulAbs hx hx) (mulAbs (Nat.le_refl (12:Int).natAbs) (mulAbs hz hz))
      have t' : (x*x-12*z*z).natAbs≤13*H^2 := by
        have s : (x*x-12*z*z).natAbs≤H*H+12*(H*H) := by
          simpa only [show (12:Int).natAbs=12 by decide,Nat.mul_assoc,Int.mul_assoc] using t
        rw [Nat.pow_two]
        omega
      have b := Nat.pow_le_pow_left t' 2
      rw [Nat.mul_pow,←Nat.pow_mul] at b
      exact b
    · unfold bot
      have p := addAbs hx (mulAbs (Nat.le_refl (2:Int).natAbs) hz)
      have q := addAbs hx (mulAbs (Nat.le_refl (6:Int).natAbs) hz)
      have p' : (x+2*z).natAbs≤3*H := by omega
      have q' : (x+6*z).natAbs≤7*H := by omega
      have b := mulAbs (mulAbs (mulAbs (mulAbs (Nat.le_refl (4:Int).natAbs) hx) hz) p') q'
      have b' : (4*x*z*(x+2*z)*(x+6*z)).natAbs≤84*H^4 := by
        simpa only [Nat.pow_succ,Nat.pow_zero,Nat.one_mul,Nat.mul_assoc,Nat.mul_comm,
          Nat.mul_left_comm,show (4:Int).natAbs=4 by decide] using b
      omega

end StrongRudin.Quartet.Pilot0124.DuplicationGcd
#print axioms StrongRudin.Quartet.Pilot0124.DuplicationGcd.duplication_raw_size

namespace StrongRudin.Quartet.Pilot0124.DuplicationGcd

def reducedSize (x z : Int) : Nat :=
  let a := top x z
  let b := bot x z
  let d : Int := Int.gcd a b
  max (a/d).natAbs (b/d).natAbs

theorem duplication_reduced_size {x z u v : Int} (primitive : u*x+v*z=1) :
    let H := max x.natAbs z.natAbs
    H^4 ≤ 2^22*reducedSize x z ∧ reducedSize x z ≤ 169*H^4 := by
  let H := max x.natAbs z.natAbs
  let a := top x z
  let b := bot x z
  let N := max a.natAbs b.natAbs
  let d := Int.gcd a b
  let W := reducedSize x z
  have size : H^4≤256*N ∧ N≤169*H^4 := duplication_raw_size x z
  have hW : W=max (a.natAbs/d) (b.natAbs/d) := by
    change max (a/(d:Int)).natAbs (b/(d:Int)).natAbs = _
    rw [Int.natAbs_ediv_of_dvd (Int.gcd_dvd_left a b),
      Int.natAbs_ediv_of_dvd (Int.gcd_dvd_right a b)]
    simp [d]
  have av : d∣a.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_left a b)
  have bv : d∣b.natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr (Int.gcd_dvd_right a b)
  have fact : d*W=N := by
    rw [hW,←Nat.mul_max_mul_left,
      Nat.mul_comm d (_ / d),Nat.div_mul_cancel av,
      Nat.mul_comm d (_ / d),Nat.div_mul_cancel bv]
  have gcd := duplication_gcd_le primitive
  constructor
  · apply Nat.le_trans size.1
    rw [←fact,←Nat.mul_assoc]
    apply Nat.mul_le_mul_right
    exact Nat.le_trans (Nat.mul_le_mul_left 256 gcd) (by decide)
  · have w : W≤N := by
      rw [hW]
      exact Nat.max_le.mpr
        ⟨Nat.le_trans (Nat.div_le_self ..) (Nat.le_max_left _ _),
        Nat.le_trans (Nat.div_le_self ..) (Nat.le_max_right _ _)⟩
    exact Nat.le_trans w size.2

theorem duplication_bit_error {x z u v : Int} (primitive : u*x+v*z=1) :
    let h := (max x.natAbs z.natAbs).log2
    let h' := (reducedSize x z).log2
    4*h≤h'+22 ∧ h'≤4*h+11 := by
  let H := max x.natAbs z.natAbs
  let W := reducedSize x z
  let h := H.log2
  let h' := W.log2
  have hw : H^4 ≤ 2^22*W ∧ W≤169*H^4 := duplication_reduced_size primitive
  have H0 : H ≠ 0 := by
    intro hz
    have xe := Nat.le_max_left x.natAbs z.natAbs
    have ze := Nat.le_max_right x.natAbs z.natAbs
    change x.natAbs≤H at xe
    change z.natAbs≤H at ze
    have x0 : x=0 := by have := Int.natAbs_eq_zero.mp (by omega : x.natAbs=0); exact this
    have z0 : z=0 := by have := Int.natAbs_eq_zero.mp (by omega : z.natAbs=0); exact this
    simp [x0,z0] at primitive
  have W0 : W≠0 := by
    intro w0
    have pos : 0<H^4 := Nat.pow_pos (Nat.pos_of_ne_zero H0)
    have hh := hw.1
    rw [w0,Nat.mul_zero] at hh
    omega
  have loH : 2^h≤H := Nat.log2_self_le H0
  have hiH : H<2^(h+1) := Nat.lt_log2_self
  have hiW : W<2^(h'+1) := Nat.lt_log2_self
  change 4*h≤h'+22 ∧ h'≤4*h+11
  constructor
  · have a := Nat.pow_le_pow_left loH 4
    rw [←Nat.pow_mul] at a
    have b := Nat.mul_lt_mul_of_pos_left hiW (by decide : 0<(2:Nat)^22)
    rw [←Nat.pow_add] at b
    have lt := Nat.lt_of_le_of_lt (Nat.le_trans a hw.1) b
    have lt' : h*4<22+(h'+1) := by
      by_cases hh : h*4<22+(h'+1)
      · exact hh
      · exact False.elim ((Nat.not_le_of_gt lt)
          (Nat.pow_le_pow_right (by decide) (by omega)))
    omega
  · have a := Nat.pow_lt_pow_left hiH (by decide : (4:Nat)≠0)
    rw [←Nat.pow_mul] at a
    have b := Nat.mul_lt_mul_of_pos_left a (by decide : 0<(169:Nat))
    have c : 169*2^((h+1)*4) ≤ 2^(4*h+12) := by
      rw [show 4*h+12=8+(h+1)*4 by omega,Nat.pow_add]
      exact Nat.mul_le_mul_right _ (by decide)
    have lt := Nat.lt_of_le_of_lt hw.2 (Nat.lt_of_lt_of_le b c)
    have hh := (Nat.log2_lt W0).2 lt
    omega

end StrongRudin.Quartet.Pilot0124.DuplicationGcd

#print axioms StrongRudin.Quartet.Pilot0124.DuplicationGcd.duplication_reduced_size
#print axioms StrongRudin.Quartet.Pilot0124.DuplicationGcd.duplication_bit_error
