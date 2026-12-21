import Lean

/-! A lower bound for the numerical multiplier cut-off in both
spectral modes. This says nothing about the later modular masks. -/
namespace StrongRudin.ThirdMaskAudit

private theorem mul_bound {a b A B : Int}
    (a0 : 0≤a) (b0 : 0≤b) (aA : a≤A) (bB : b≤B) : 0≤a*b ∧ a*b≤A*B :=
  ⟨Int.mul_nonneg a0 b0,Int.le_trans (Int.mul_le_mul_of_nonneg_right aA b0)
    (Int.mul_le_mul_of_nonneg_left bB (Int.le_trans a0 aA))⟩

private theorem difference_sq_bound {a b M : Int}
    (a0 : 0≤a) (b0 : 0≤b) (aM : a≤M) (bM : b≤M) : (a-b)^2≤M^2 := by
  by_cases h : 0≤a-b
  · have g := (mul_bound h h (show a-b≤M by omega) (show a-b≤M by omega)).2
    simpa only [Int.pow_succ,Int.pow_zero,Int.one_mul] using g
  · have hb : 0≤b-a := by omega
    have g := (mul_bound hb hb (show b-a≤M by omega) (show b-a≤M by omega)).2
    have eq : (a-b)^2=(b-a)*(b-a) := by grind
    have eqM : M^2=M*M := by grind
    rwa [eq,eqM]

def double (u v x z : Int) : Int × Int :=
  ((x*x-u*v*z*z)^2,4*x*z*(x+u*z)*(x+v*z))

private theorem two_pow_nonneg (n : Nat) : 0≤(2:Int)^n := Int.pow_nonneg (by decide)

private theorem power_split (k t : Nat) :
    (2:Int)^k*((2:Int)^t)^4=(2:Int)^(k+4*t) := by
  rw [Int.pow_add, Nat.mul_comm 4 t,Int.pow_mul]

theorem double_bound {u v x z : Int} (t : Nat)
    (u0 : 0≤u) (v0 : 0≤v) (x0 : 0≤x) (z0 : 0≤z)
    (ub : u≤(2:Int)^22) (vb : v≤(2:Int)^22)
    (xb : x≤(2:Int)^t) (zb : z≤(2:Int)^t) :
    0≤(double u v x z).1 ∧ 0≤(double u v x z).2 ∧
    (double u v x z).1≤(2:Int)^(88+4*t) ∧ (double u v x z).2≤(2:Int)^(88+4*t) := by
  let H := (2:Int)^t
  have H0 : 0≤H := two_pow_nonneg t
  have H2 : 0≤H*H := Int.mul_nonneg H0 H0
  have ax := mul_bound x0 x0 xb xb
  have az := mul_bound z0 z0 zb zb
  have uv := mul_bound u0 v0 ub vb
  have part := mul_bound uv.1 az.1 uv.2 az.2
  let M := (2:Int)^44*(H*H)
  have one : H*H ≤ M := by
    have h := Int.mul_le_mul_of_nonneg_right (show (1:Int)≤2^44 by decide) H2
    simpa only [Int.one_mul] using h
  have partM : u*v*(z*z)≤M := by
    change u*v*(z*z)≤(2:Int)^44*(H*H)
    rw [show (2:Int)^44=2^22*2^22 by decide]
    exact part.2
  have xz := mul_bound x0 z0 xb zb
  have uz := mul_bound u0 z0 ub zb
  have vz := mul_bound v0 z0 vb zb
  have unit : (1:Int)+(2:Int)^22≤2^23 := by decide
  have boundLinear := Int.mul_le_mul_of_nonneg_right unit H0
  have xt : x+u*z≤(2:Int)^23*H := by
    have eh : ((1:Int)+2^22)*H=H+2^22*H := by grind
    rw [eh] at boundLinear
    omega
  have vt : x+v*z≤(2:Int)^23*H := by
    have eh : ((1:Int)+2^22)*H=H+2^22*H := by grind
    rw [eh] at boundLinear
    omega
  have mix := mul_bound (show 0≤x+u*z by omega) (show 0≤x+v*z by omega) xt vt
  have zpart := mul_bound xz.1 mix.1 xz.2 mix.2
  have zfour := mul_bound (show (0:Int)≤4 by decide) zpart.1 (Int.le_refl _) zpart.2
  have normZ : (4:Int)*(H*H*((2:Int)^23*H*((2:Int)^23*H))) = (2:Int)^48*H^4 := by
    have coeff : (4:Int)*2^23*2^23=2^48 := by decide
    calc
      _ = ((4:Int)*2^23*2^23)*H^4 := by grind
      _ = _ := by rw [coeff]
  have normM : M^2 = (2:Int)^88*H^4 := by
    have coeff : (2:Int)^44*2^44=2^88 := by decide
    calc
      _ = ((2:Int)^44*2^44)*H^4 := by dsimp [M]; grind
      _ = _ := by rw [coeff]
  have zd := Int.mul_le_mul_of_nonneg_right (show (2:Int)^48≤2^88 by decide)
    (Int.pow_nonneg H0 : 0≤H^4)
  rw [normZ] at zfour
  have zRewrite : 4*x*z*(x+u*z)*(x+v*z)=4*(x*z*((x+u*z)*(x+v*z))) := by grind
  have xRewrite : x*x-u*v*z*z=x*x-u*v*(z*z) := by grind
  unfold double
  rw [zRewrite,xRewrite,← power_split,← show H=(2:Int)^t from rfl]
  have xx := difference_sq_bound ax.1 part.1 (Int.le_trans ax.2 one) partM
  rw [normM] at xx
  exact ⟨Int.sq_nonneg _,zfour.1,xx,Int.le_trans zfour.2 zd⟩

def expBound : Nat → Nat
  | 0 => 22
  | k+1 => 88+4*expBound k

theorem bound_closed (k : Nat) : 3*expBound k+88 = 154*4^k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [expBound,Nat.pow_succ]
    omega

theorem reduced_coordinates {a b g : Int} (a0 : 0≤a) (b0 : 0≤b) (g0 : 0≤g) :
    0≤a/g ∧ a/g≤a ∧ 0≤b/g ∧ b/g≤b :=
  ⟨Int.ediv_nonneg a0 g0,Int.ediv_le_self g a0,Int.ediv_nonneg b0 g0,Int.ediv_le_self g b0⟩

/-- Repeated C++ doubling at exact integer projective coordinates. -/
def doubles (u v a : Int) : Nat → Int × Int
  | 0 => (a,1)
  | j+1 =>
    let w := doubles u v a j
    let p := double u v w.1 w.2
    let g : Int := Int.gcd p.1 p.2
    (p.1/g,p.2/g)

theorem doubled_height {u v a : Int} (u0 : 0≤u) (v0 : 0≤v) (a0 : 0≤a)
    (ub : u≤2^22) (vb : v≤2^22) (ab : a≤2^22) (k : Nat) :
    let p := doubles u v a k
    0≤p.1 ∧ 0≤p.2 ∧ p.1≤2^expBound k ∧ p.2≤2^expBound k := by
  induction k with
  | zero => exact ⟨a0,(by decide : (0:Int)≤1),ab,(by decide : (1:Int)≤2^22)⟩
  | succ k ih =>
    dsimp only at ih
    let w := doubles u v a k
    let p := double u v w.1 w.2
    let g : Int := Int.gcd p.1 p.2
    have hx := double_bound (expBound k) u0 v0 ih.1 ih.2.1 ub vb ih.2.2.1 ih.2.2.2
    have hr := reduced_coordinates hx.1 hx.2.1 (g := g) (by dsimp [g]; omega)
    exact ⟨hr.1,hr.2.2.1,Int.le_trans hr.2.1 hx.2.2.1,Int.le_trans hr.2.2.2 hx.2.2.2⟩

theorem log_le_of_bound {G t : Nat} (h : G≤2^t) : G.log2≤t := by
  by_cases z : G=0
  · simp [z]
  · apply Nat.le_of_not_gt
    intro big
    have low := (Nat.le_log2 z).mp (show t+1≤G.log2 by omega)
    rw [Nat.pow_succ] at low
    have hp := Nat.two_pow_pos t
    omega

/-- For both the 4600-bit and the 4274-bit cap, the integer height
test keeps 3,5,7,9 before any modular pruning. -/
theorem nine_le_multiplier_cutoff {G k H Cd Cu : Nat}
    (height : G≤2^expBound k) (cap : 4274≤H) :
    9^2*(3*G.log2-Cd) ≤ (3*H+Cu)*4^k := by
  have hl := log_le_of_bound height
  have c := bound_closed k
  have num : 3*G.log2-Cd ≤ 154*4^k := by omega
  have p := Nat.mul_le_mul_left (9^2) num
  have p' := Nat.mul_le_mul_right (4^k) (show (9^2:Nat)*154≤3*H+Cu by omega)
  exact Nat.le_trans
    (show 9^2*(3*G.log2-Cd)≤(9^2*154)*4^k by simpa only [Nat.mul_assoc] using p) p'

/-- Literal normalized shape parameters of either current production
mode; this plugs the arithmetic coordinates into the cutoff proof. -/
theorem current_shape_keeps_nine {b c d : Int} {k H Cd Cu : Nat}
    (b0 : 0<b) (bc : b<c) (cd : c<d) (width : d≤2020) (cap : 4274≤H) :
    let w := doubles (b*(d-c)) (c*(d-b)) (b*c) k
    let G := max w.1.toNat w.2.toNat
    9^2*(3*G.log2-Cd) ≤ (3*H+Cu)*4^k := by
  let w := doubles (b*(d-c)) (c*(d-b)) (b*c) k
  have ub := mul_bound (show 0≤b by omega) (show 0≤d-c by omega)
    (show b≤2020 by omega) (show d-c≤2020 by omega)
  have vb := mul_bound (show 0≤c by omega) (show 0≤d-b by omega)
    (show c≤2020 by omega) (show d-b≤2020 by omega)
  have ab := mul_bound (show 0≤b by omega) (show 0≤c by omega)
    (show b≤2020 by omega) (show c≤2020 by omega)
  have limit : (2020:Int)*2020≤2^22 := by decide
  have p := doubled_height ub.1 vb.1 ab.1 (Int.le_trans ub.2 limit)
    (Int.le_trans vb.2 limit) (Int.le_trans ab.2 limit) k
  have x : w.1.toNat ≤ 2^expBound k := by
    have j : w.1 ≤ ((2^expBound k:Nat):Int) := by
      rw [Int.natCast_pow]
      exact p.2.2.1
    simpa only [Int.toNat_natCast] using Int.toNat_le_toNat j
  have z : w.2.toNat ≤ 2^expBound k := by
    have j : w.2 ≤ ((2^expBound k:Nat):Int) := by
      rw [Int.natCast_pow]
      exact p.2.2.2
    simpa only [Int.toNat_natCast] using Int.toNat_le_toNat j
  exact nine_le_multiplier_cutoff (Nat.max_le.mpr ⟨x,z⟩) cap

end StrongRudin.ThirdMaskAudit

#print axioms StrongRudin.ThirdMaskAudit.double_bound
#print axioms StrongRudin.ThirdMaskAudit.doubled_height
#print axioms StrongRudin.ThirdMaskAudit.nine_le_multiplier_cutoff
#print axioms StrongRudin.ThirdMaskAudit.current_shape_keeps_nine
