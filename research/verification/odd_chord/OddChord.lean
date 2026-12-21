import Std

/-!
  Chord bounds for odd multiples. Only Std and kernel reduction.
  A is the anchor square, q the original step, rho the dilation.
  X j / Z j is the abscissa of (2*j+1)T. The squarefree / rank
  calculation is deliberately outside this file.
-/
namespace StrongRudin.OddChord

def H (v X Z : Nat) := X + v*Z
def radius (b c d : Nat) := d-b+c
def evenX (b c d : Nat) := (d-(b+c))^2

theorem tangent_height {b c d : Nat} (h : b+c ≤ d) :
    H (c*(d-b)) (evenX b c d) 4 = (radius b c d)^2 := by
  unfold H evenX radius
  have e : d-b = (d-(b+c))+c := by omega
  rw [e]
  grind

theorem initial_height {b c d : Nat} (h : b+c ≤ d) :
    H (c*(d-b)) (b*c) 1 = c*d := by
  have e : d = b+(d-b) := by omega
  unfold H
  calc
    _ = c * (b+(d-b)) := by grind
    _ = _ := by rw [← e]

theorem chord_height {i j u v X Z Y W : Nat}
    (huv : u ≤ v) (hx : 0 < X) (hy : 0 < Y)
    (div : i*j ∣ (X*Y+v*(X*W+Y*Z)+u*v*Z*W)^2) :
    i*j ≤ (H v X Z)^2 * (H v Y W)^2 := by
  have h : 0 < X*Y := Nat.mul_pos hx hy
  have hp : 0 < X*Y+v*(X*W+Y*Z)+u*v*Z*W := by omega
  apply Nat.le_trans (Nat.le_of_dvd (Nat.pow_pos hp) div)
  have h' := Nat.mul_le_mul_right W
    (Nat.mul_le_mul_right Z (Nat.mul_le_mul_right v huv))
  have he : (H v X Z)^2 * (H v Y W)^2 =
      (X*Y+v*(X*W+Y*Z)+v*v*Z*W)^2 := by unfold H; grind
  rw [he]
  exact Nat.pow_le_pow_left (Nat.add_le_add_left h' _) _

theorem ratio {h : Nat → Nat} {R : Nat} (pos : ∀ j, 0 < h j)
    (step : ∀ j, h (j-1)*h (j+1) ≤ (h j)^2 * (R^2)^2)
    (j : Nat) : h (j+1) ≤ h j * R^(4*(j+1)) := by
  induction j with
  | zero =>
    have h0 := step 0
    apply Nat.le_of_mul_le_mul_left _ (pos 0)
    exact Nat.le_trans h0 (Nat.le_of_eq (by grind))
  | succ j ih =>
    apply Nat.le_of_mul_le_mul_left _ (pos j)
    have h1 := step (j+1)
    rw [Nat.add_sub_cancel] at h1
    calc
      _ ≤ (h (j+1))^2 * (R^2)^2 := h1
      _ = h (j+1) * (h (j+1) * (R^2)^2) := by grind
      _ ≤ (h j * R^(4*(j+1))) * (h (j+1) * (R^2)^2) :=
        Nat.mul_le_mul_right _ ih
      _ = h j * (h (j+1)*R^(4*(j+1+1))) := by
        rw [show 4*(j+1+1) = 4*(j+1)+4 by omega, Nat.pow_add]
        grind

theorem ladder {h : Nat → Nat} {R : Nat} (pos : ∀ j, 0 < h j)
    (step : ∀ j, h (j-1)*h (j+1) ≤ (h j)^2 * (R^2)^2)
    (j : Nat) : h j ≤ h 0 * R^(2*j*(j+1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    refine Nat.le_trans (ratio pos step j) ?_
    refine Nat.le_trans (Nat.mul_le_mul_right _ ih) (Nat.le_of_eq ?_)
    rw [show 2*(j+1)*(j+1+1) = 2*j*(j+1)+4*(j+1) by grind, Nat.pow_add]
    exact Nat.mul_assoc _ _ _

def Slope (A q rho b c d X Z : Nat) : Prop :=
  (X-b*c*Z)*A = b*c*d*Z*rho*q ∨
  (b*c*Z-X)*A = b*c*d*Z*rho*q

theorem slope_height {A q rho b c d X Z : Nat}
    (hq : 0 < q) (hr : 0 < rho) (hb : 0 < b) (hbc : b < c)
    (hcd : c < d) (hz : 0 < Z) (h : b+c ≤ d)
    (co : q.Coprime A) (s : Slope A q rho b c d X Z) :
    q ≤ H (c*(d-b)) X Z := by
  have e : 0 < b*c*d*Z*rho*q := Nat.mul_pos (Nat.mul_pos (Nat.mul_pos
    (Nat.mul_pos (Nat.mul_pos hb (by omega)) (by omega)) hz) hr) hq
  have aux : ∀ k : Nat, k*A = b*c*d*Z*rho*q → q ≤ k := by
    intro k he
    have hk : 0 < k := Nat.pos_of_dvd_of_pos (Nat.dvd_mul_right k A) (he ▸ e)
    exact Nat.le_of_dvd hk (co.dvd_of_dvd_mul_right
      (he.symm ▸ Nat.dvd_mul_left q (b*c*d*Z*rho)))
  have t : b*c*Z ≤ c*(d-b)*Z := by
    rw [Nat.mul_comm b c]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left c (by omega))
  unfold H
  rcases s with forward | reverse
  · have := aux _ forward
    omega
  · have := aux _ reverse
    omega

/-- At T = (bc,bcd) the duplication numerator and denominator
    are (bcd)^2 (d-b-c)^2 and 4 (bcd)^2, respectively. -/
theorem twice_T {b c d : Nat} (h : b+c ≤ d) :
    let u := b*(d-c)
    let v := c*(d-b)
    (u*v-(b*c)^2)^2 = (b*c*d)^2 * evenX b c d ∧
    4*(b*c)*(b*c+u)*(b*c+v) = 4*(b*c*d)^2 := by
  dsimp [evenX]
  have e : d-b = (d-(b+c))+c := by omega
  have f : d-c = (d-(b+c))+b := by omega
  have g : d = d-(b+c)+(b+c) := by omega
  have t : b*(d-c)*(c*(d-b)) = (b*c)^2+b*c*d*(d-(b+c)) := by
    rw [f,e]
    conv => rhs; arg 2; arg 1; arg 2; rw [g]
    grind
  rw [t,Nat.add_sub_cancel_left]
  have l : b*c+b*(d-c) = b*d := by
    rw [← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  have r : b*c+c*(d-b) = c*d := by
    rw [Nat.mul_comm b c, ← Nat.mul_add, Nat.add_sub_of_le (by omega)]
  rw [l,r]
  grind

def ChordData (b c d : Nat) (X Z : Nat → Nat) : Prop :=
  X 0 = b*c ∧ Z 0 = 1 ∧ (∀ j, 0 < X j) ∧
  ∀ j, let v := c*(d-b)
       let u := b*(d-c)
       let Y := evenX b c d
       H v (X (j-1)) (Z (j-1)) * H v (X (j+1)) (Z (j+1)) ∣
         (X j*Y+v*(X j*4+Y*Z j)+u*v*Z j*4)^2

theorem original_step {A q rho b c d j : Nat} {X Z : Nat → Nat}
    (hq : 0 < q) (hr : 0 < rho) (hb : 0 < b) (hbc : b < c)
    (hcd : c < d) (h : b+c < d) (co : q.Coprime A)
    (ch : ChordData b c d X Z)
    (hz : 0 < Z j) (s : Slope A q rho b c d (X j) (Z j)) :
    q ≤ c*d * radius b c d ^ (2*j*(j+1)) := by
  let v := c*(d-b)
  let f := fun i => H v (X i) (Z i)
  obtain ⟨x,z,pos,div⟩ := ch
  have fp : ∀ i, 0 < f i := fun i => Nat.lt_of_lt_of_le (pos i) (Nat.le_add_right _ _)
  have hv : b*(d-c) ≤ c*(d-b) := Nat.mul_le_mul (Nat.le_of_lt hbc) (by omega)
  have hy : 0 < evenX b c d := Nat.pow_pos (by omega)
  have fs : ∀ i, f (i-1)*f (i+1) ≤ (f i)^2 * (radius b c d ^ 2)^2 := by
    intro i
    rw [← tangent_height (Nat.le_of_lt h)]
    exact chord_height (W:=4) hv (pos i) hy (div i)
  have f0 : f 0 = c*d := by unfold f v; rw [x,z,initial_height (Nat.le_of_lt h)]
  have t := ladder fp fs j
  rw [f0] at t
  exact Nat.le_trans (slope_height hq hr hb hbc hcd hz (Nat.le_of_lt h) co s) t

def cap (j : Nat) := 2020^2 * 4040^(2*j*(j+1))

theorem bounded {b c d j k : Nat} (hc : c < d) (hd : d ≤ 2020) (hj : j ≤ k) :
    c*d * radius b c d ^ (2*j*(j+1)) ≤ cap k := by
  have h : radius b c d ≤ 4040 := by unfold radius; omega
  apply Nat.mul_le_mul
  · rw [Nat.pow_two]
    exact Nat.mul_le_mul (by omega) hd
  exact Nat.le_trans (Nat.pow_le_pow_left h _)
    (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.mul_le_mul_left _ hj)
      (Nat.add_le_add_right hj 1)))

set_option exponentiation.threshold 4500 in
theorem no_tiny {A q rho b c d j : Nat} {X Z : Nat → Nat}
    (high : 2^1748 ≤ q) (hr : 0 < rho) (hb : 0 < b) (hbc : b < c)
    (hcd : c < d) (h : b+c < d) (hd : d ≤ 2020) (co : q.Coprime A)
    (ch : ChordData b c d X Z)
    (hz : 0 < Z j) (s : Slope A q rho b c d (X j) (Z j)) :
    17 < 2*j+1 := by
  have hq := Nat.lt_of_lt_of_le (show 0 < 2^1748 by decide +kernel) high
  by_cases hj : j ≤ 8
  · have t := Nat.le_trans (original_step hq hr hb hbc hcd h co ch hz s)
      (bounded hcd hd hj)
    exact False.elim ((Nat.not_lt_of_ge (Nat.le_trans high t))
      (show cap 8 < 2^1748 by decide +kernel))
  omega

theorem cap_bits :
    cap 1 < 2^70 ∧ cap 2 < 2^166 ∧ cap 3 < 2^310 ∧ cap 4 < 2^502 ∧
    cap 5 < 2^741 ∧ cap 6 < 2^1029 ∧ cap 7 < 2^1364 ∧ cap 8 < 2^1748 ∧
    cap 9 < 2^2179 ∧ cap 10 < 2^2658 ∧ cap 11 < 2^3185 ∧ cap 12 < 2^3760 := by
  decide +kernel

#print axioms twice_T
#print axioms original_step
#print axioms no_tiny
#print axioms cap_bits
end StrongRudin.OddChord



namespace StrongRudin.OddChord

/-- The anchor A at offset zero, B at b and D at d.
    Linear interpolation is independent of orientation and dilation.
    The presented fraction X/Z is primitive. -/
theorem anchor_upper {A B D X Z b c d : Nat}
    (ha : 0 < A)
    (co : Z.Coprime X)
    (eq : A * X = b*c*D*Z) (interp : b*D+(d-b)*A = d*B) :
    X + c*(d-b)*Z ≤ c*d*B := by
  have dv : Z ∣ A := co.dvd_of_dvd_mul_right
      (eq.symm ▸ Nat.dvd_mul_left Z (b*c*D))
  have le := Nat.le_of_dvd ha dv
  apply Nat.le_of_mul_le_mul_left _ ha
  calc
    A*(X+c*(d-b)*Z) = A*X + A*(c*(d-b)*Z) := Nat.mul_add _ _ _
    _ = (c*Z) * (b*D+(d-b)*A) := by rw [eq]; grind
    _ = Z*(c*d*B) := by rw [interp]; grind
    _ ≤ A*(c*d*B) := Nat.mul_le_mul_right _ le

def cancelBound (u v : Nat) := 4*(u*v*(v-u))^4
def constant (u v : Nat) := cancelBound u v * v^2

/-- g is the common cancellation of the duplication numerator
    and denominator. The project proves g | 4(uv(v-u))^4. -/
theorem dup_height {X Z u v g Y W : Nat}
    (hu : 0 < u) (hv : u < v) (hg : 0 < g)
    (gc : g ∣ cancelBound u v)
    (a : g*Y + 2*X^2*(u*v*Z^2) = X^4+(u*v*Z^2)^2)
    (b : g*W = 4*X*Z*(X+u*Z)*(X+v*Z)) :
    Y+v*W ≤ (X+v*Z)^4 ∧ (X+v*Z)^4 ≤ constant u v * (Y+v*W) := by
  have e : g*(Y+v*W) = (X^2+2*v*X*Z+u*v*Z^2)^2 := by
    apply Nat.add_right_cancel (m:=2*X^2*(u*v*Z^2))
    calc
      _ = (g*Y+2*X^2*(u*v*Z^2))+v*(g*W) := by grind
      _ = _ := by rw [a,b]; grind
  have h : X^2+2*v*X*Z+u*v*Z^2 ≤ (X+v*Z)^2 := by
    have he : (X+v*Z)^2 = X^2+2*v*X*Z+v*v*Z^2 := by grind
    rw [he]
    exact Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right v (Nat.le_of_lt hv))) _
  have l : (X+v*Z)^2 ≤ v*(X^2+2*v*X*Z+u*v*Z^2) := by
    have hv' : 1 ≤ v := by omega
    have le1 := Nat.mul_le_mul_right (X^2+2*v*X*Z) hv'
    have le2 := Nat.mul_le_mul_right (v*v*Z^2) (show 1 ≤ u from hu)
    calc
      _ = 1*(X^2+2*v*X*Z)+1*(v*v*Z^2) := by grind
      _ ≤ v*(X^2+2*v*X*Z)+u*(v*v*Z^2) := Nat.add_le_add le1 le2
      _ = _ := by grind
  constructor
  · calc
      _ = 1*(Y+v*W) := (Nat.one_mul _).symm
      _ ≤ g*(Y+v*W) := Nat.mul_le_mul_right _ hg
      _ = _ := e
      _ ≤ ((X+v*Z)^2)^2 := Nat.pow_le_pow_left h 2
      _ = _ := (Nat.pow_mul (X+v*Z) 2 2).symm
  · have hc : 0 < cancelBound u v := by
      have t : 0 < u*v*(v-u) := Nat.mul_pos (Nat.mul_pos hu (by omega)) (by omega)
      exact Nat.mul_pos (by decide) (Nat.pow_pos t)
    calc
      _ = ((X+v*Z)^2)^2 := Nat.pow_mul _ 2 2
      _ ≤ (v*(X^2+2*v*X*Z+u*v*Z^2))^2 := Nat.pow_le_pow_left l 2
      _ = v^2 * (g*(Y+v*W)) := by rw [Nat.mul_pow,← e]
      _ = g*v^2 * (Y+v*W) := by grind
      _ ≤ constant u v*(Y+v*W) :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_of_dvd hc gc))

#print axioms anchor_upper
#print axioms dup_height
end StrongRudin.OddChord


set_option exponentiation.threshold 2048
set_option maxRecDepth 4000
namespace StrongRudin.OddChord

/-- h i = X+vZ at iS, including h 0 = 1, with S = 16T.
    d i = X+vZ at 2iS. The inputs are chord products and a lower
    duplication estimate. No canonical height or limit occurs. -/
structure HeightData (h d : Nat → Nat) (C : Nat) : Prop where
  one : h 0 = 1
  pos : ∀ i, 0 < h i
  ch : ∀ i, h i*h (i+2) ≤ (h (i+1)*h 1)^2
  rev : ∀ i, d (i+1)*d 1 ≤ (h i*h (i+2))^2
  dup : ∀ i, (h i)^4 ≤ C*d i

variable {h d : Nat → Nat} {C : Nat}

theorem lower_chord (H : HeightData h d C) (i : Nat) :
    (h (i+1)*h 1)^2 ≤ C*(h i*h (i+2)) := by
  have p : ((h (i+1)*h 1)^2)^2 ≤ (C*(h i*h (i+2)))^2 := by
    calc
      _ = (h (i+1))^4 * (h 1)^4 := by grind
      _ ≤ (C*d (i+1))*(C*d 1) := Nat.mul_le_mul (H.dup _) (H.dup _)
      _ = C^2 * (d (i+1)*d 1) := by grind
      _ ≤ C^2 * (h i*h (i+2))^2 := Nat.mul_le_mul_left _ (H.rev i)
      _ = _ := (Nat.mul_pow _ _ _).symm
  exact Nat.le_of_not_lt (fun z => Nat.not_le_of_gt (Nat.pow_lt_pow_left z (by decide)) p)

theorem upper_ratio (H : HeightData h d C) (i : Nat) :
    h (i+1) ≤ h i * h 1 ^ (2*i+1) := by
  induction i with
  | zero => simp [H.one]
  | succ i ih =>
    apply Nat.le_of_mul_le_mul_left _ (H.pos i)
    calc
      _ ≤ (h (i+1)*h 1)^2 := H.ch i
      _ = h (i+1) * (h (i+1)*h 1^2) := by grind
      _ ≤ (h i * h 1^(2*i+1)) * (h (i+1)*h 1^2) := Nat.mul_le_mul_right _ ih
      _ = _ := by
        rw [show 2*(i+1)+1 = 2*i+1+2 by omega, Nat.pow_add (h 1) (2*i+1)]
        grind

theorem lower_ratio (H : HeightData h d C) (i : Nat) :
    h i * h 1 ^ (2*i+1) ≤ C^i * h (i+1) := by
  induction i with
  | zero => simp [H.one]
  | succ i ih =>
    apply Nat.le_of_mul_le_mul_left _ (H.pos i)
    calc
      _ = (h i * h 1^(2*i+1)) * (h (i+1)*h 1^2) := by
        rw [show 2*(i+1)+1 = 2*i+1+2 by omega, Nat.pow_add (h 1) (2*i+1)]
        grind
      _ ≤ (C^i * h (i+1)) * (h (i+1)*h 1^2) := Nat.mul_le_mul_right _ ih
      _ = C^i * (h (i+1)*h 1)^2 := by grind
      _ ≤ C^i * (C*(h i*h (i+2))) := Nat.mul_le_mul_left _ (lower_chord H i)
      _ = _ := by rw [Nat.pow_succ]; grind

def pairs : Nat → Nat
  | 0 => 0
  | n+1 => pairs n+n

theorem twice_pairs (m : Nat) : 2*pairs m + m = m^2 := by
  induction m with
  | zero => decide
  | succ m ih => rw [pairs]; grind

theorem both_sides (H : HeightData h d C) (m : Nat) :
    h m ≤ h 1^(m^2) ∧ h 1^(m^2) ≤ C^(pairs m) * h m := by
  induction m with
  | zero => simp [H.one,pairs]
  | succ i ih =>
    rw [show (i+1)^2 = i^2+(2*i+1) by grind, Nat.pow_add]
    constructor
    · exact Nat.le_trans (upper_ratio H i) (Nat.mul_le_mul_right _ ih.1)
    · calc
        _ ≤ C^(pairs i)*h i*h 1^(2*i+1) := Nat.mul_le_mul_right _ ih.2
        _ = C^(pairs i)*(h i*h 1^(2*i+1)) := Nat.mul_assoc _ _ _
        _ ≤ C^(pairs i)*(C^i*h (i+1)) := Nat.mul_le_mul_left _ (lower_ratio H i)
        _ = _ := by rw [pairs,Nat.pow_add,Nat.mul_assoc]

/-- t i is the height of 2^i P. -/
def DupData (t : Nat → Nat) (C : Nat) := ∀ i, t (i+1) ≤ t i^4 ∧ t i^4 ≤ C*t (i+1)

theorem dup_four {t : Nat → Nat} (H : DupData t C) :
    t 4 ≤ (t 0)^256 ∧ (t 0)^256 ≤ C^85*t 4 := by
  have step : ∀ i a b : Nat, t i ≤ t 0^a → t 0^a ≤ C^b*t i →
      t (i+1) ≤ t 0^(a*4) ∧ t 0^(a*4) ≤ C^(b*4+1)*t (i+1) := by
    intro i a b l u
    rw [Nat.pow_mul,Nat.pow_succ C (b*4),Nat.pow_mul C b]
    constructor
    · exact Nat.le_trans (H i).1 (Nat.pow_le_pow_left l 4)
    · refine Nat.le_trans (Nat.pow_le_pow_left u 4) ?_
      rw [Nat.mul_pow, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (H i).2
  have h1 := step 0 1 0 (by simp) (by simp)
  have h2 := step 1 4 1 h1.1 h1.2
  have h3 := step 2 16 5 h2.1 h2.2
  exact step 3 64 21 h3.1 h3.2

/-- A single pair of tests for every m. L and U can be bounds on
    the original step and on cd times the largest root squared. -/
theorem band {t : Nat → Nat} {m L U : Nat}
    (H : HeightData h d C) (D : DupData t C) (eq : t 4 = h m)
    (lo : L ≤ t 0) (hi : t 0 ≤ U) :
    L^256 ≤ C^85 * h 1^(m^2) ∧ h 1^(m^2) ≤ C^(pairs m)*U^256 := by
  have a := dup_four D
  rw [eq] at a
  have b := both_sides H m
  exact ⟨Nat.le_trans (Nat.pow_le_pow_left lo 256)
    (Nat.le_trans a.2 (Nat.mul_le_mul_left _ b.1)),
    Nat.le_trans b.2 (Nat.mul_le_mul_left _
      (Nat.le_trans a.1 (Nat.pow_le_pow_left hi 256)))⟩

theorem dup_five {t : Nat → Nat} (H : DupData t C) :
    t 5 ≤ (t 0)^1024 ∧ (t 0)^1024 ≤ C^341*t 5 := by
  have step : ∀ i a b : Nat, t i ≤ t 0^a → t 0^a ≤ C^b*t i →
      t (i+1) ≤ t 0^(a*4) ∧ t 0^(a*4) ≤ C^(b*4+1)*t (i+1) := by
    intro i a b l u
    rw [Nat.pow_mul,Nat.pow_succ C (b*4),Nat.pow_mul C b]
    constructor
    · exact Nat.le_trans (H i).1 (Nat.pow_le_pow_left l 4)
    · refine Nat.le_trans (Nat.pow_le_pow_left u 4) ?_
      rw [Nat.mul_pow, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (H i).2
  have h1 := step 0 1 0 (by simp) (by simp)
  have h2 := step 1 4 1 h1.1 h1.2
  have h3 := step 2 16 5 h2.1 h2.2
  have h4 := step 3 64 21 h3.1 h3.2
  exact step 4 256 85 h4.1 h4.2

/-- A single pair of tests for every m. L and U can be bounds on
    the original step and on cd times the largest root squared. -/
theorem band_five {t : Nat → Nat} {m L U : Nat}
    (H : HeightData h d C) (D : DupData t C) (eq : t 5 = h m)
    (lo : L ≤ t 0) (hi : t 0 ≤ U) :
    L^1024 ≤ C^341 * h 1^(m^2) ∧ h 1^(m^2) ≤ C^(pairs m)*U^1024 := by
  have a := dup_five D
  rw [eq] at a
  have b := both_sides H m
  exact ⟨Nat.le_trans (Nat.pow_le_pow_left lo 1024)
    (Nat.le_trans a.2 (Nat.mul_le_mul_left _ b.1)),
    Nat.le_trans b.2 (Nat.mul_le_mul_left _
      (Nat.le_trans a.1 (Nat.pow_le_pow_left hi 1024)))⟩


def possible (p extra L U a c m : Nat) : Prop :=
  L*p ≤ c*extra + (a+1)*m^2 ∧ a*m^2 ≤ c*pairs m + U*p

theorem power_test {p extra L U a c A m : Nat}
    (ha : 2^a ≤ A) (hb : A ≤ 2^(a+1)) (hc : C ≤ 2^c)
    (lo : (2^L)^p ≤ C^extra * A^(m^2))
    (hi : A^(m^2) ≤ C^(pairs m)*(2^U)^p) :
    possible p extra L U a c m := by
  constructor
  · have e := Nat.le_trans lo (Nat.mul_le_mul (Nat.pow_le_pow_left hc _)
        (Nat.pow_le_pow_left hb _))
    rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add] at e
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e
  · have e := Nat.le_trans (Nat.pow_le_pow_left ha _) (Nat.le_trans hi
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hc _)))
    rw [← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_mul,← Nat.pow_add] at e
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp e

theorem bit_test {t : Nat → Nat} {m L U a c : Nat}
    (H : HeightData h d C) (D : DupData t C) (eq : t 5 = h m)
    (lo : 2^L ≤ t 0) (hi : t 0 ≤ 2^U)
    (ha : 2^a ≤ h 1) (hb : h 1 ≤ 2^(a+1)) (hc : C ≤ 2^c) :
    possible 1024 341 L U a c m := by
  have e := band_five H D eq lo hi
  exact power_test ha hb hc e.1 e.2

theorem sentinel {p extra L U a c m : Nat}
    (ok : possible p extra L U a c m)
    (gap : 2*(U*p) < (2*a-c)*257^2) : m < 257 := by
  have b : (2*a-c)*m^2 ≤ 2*(U*p) := by
    have z := Nat.mul_le_mul_left c (show 2*pairs m ≤ m^2 by
      have := twice_pairs m; omega)
    rw [Nat.sub_mul, Nat.mul_assoc, Nat.mul_left_comm c 2] at *
    have := ok.2
    omega
  exact Nat.lt_of_not_ge (fun bad =>
    Nat.not_le_of_gt gap (Nat.le_trans
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bad _)) b))

theorem pairs_eq (m : Nat) : m*(m-1)/2 = pairs m := by
  apply Nat.div_eq_of_eq_mul_right (by decide)
  have t := twice_pairs m
  rw [Nat.mul_sub,Nat.mul_one,Nat.pow_two] at *
  omega

#print axioms pairs_eq
#print axioms band
#print axioms bit_test
#print axioms sentinel
end StrongRudin.OddChord
