import Std
open Lean.Grind
open Lean.Grind.OrderedRing
namespace StrongRudin.SortedSigns
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

theorem scalar {c d μ : R} (hc : 0 ≤ c) (hc' : c ≤ 11) :
    64*μ^2*c ≤ μ*d*c*(64+c)+1408*(μ-d)^2 := by
  have h : 0 ≤ 5632-(64+c)^2 := by
    have a := mul_nonneg (show 0 ≤ 11-c by grind) (show 0 ≤ 139+c by grind)
    grind
  have a := mul_nonneg h (sq_nonneg (a:=μ-d))
  have b := sq_nonneg (a:=2*μ*c-(64+c)*(μ-d))
  grind

variable {I P : Type}

def tot (s : List I) (f : I → R) : R := (s.map f).sum

theorem tot_mono (s : List I) (f g : I → R) (h : ∀ i, f i ≤ g i) :
    tot s f ≤ tot s g := by
  induction s with
  | nil => simp [tot] <;> grind
  | cons i l ih =>
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    have := h i
    grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem tot_mul (s : List I) (f : I → R) (a : R) :
    tot s (fun i => a*f i) = a*tot s f := by
  induction s with
  | nil => simp [tot]; grind
  | cons i l ih =>
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem tot_add (s : List I) (f g : I → R) :
    tot s (fun i => f i+g i) = tot s f + tot s g := by
  induction s with
  | nil => simp [tot] <;> grind
  | cons i l ih =>
    simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem tot_flip (s : List I) (t : List P) (f : I → P → R) :
    tot s (fun i => tot t (f i)) = tot t (fun p => tot s (fun i => f i p)) := by
  induction s with
  | nil =>
    simp [tot]
    induction t with
    | nil => simp
    | cons p u ih => rw [List.map_cons,List.sum_cons]; grind
  | cons i l ih =>
    have aux (n : I) (q : List I) (g : I → R) :
        tot (n::q) g = g n + tot q g := by simp [tot]
    simp only [aux]
    rw [tot_add,ih]

/-- z i p is the squared coordinate of the unit sign column p multiplied
    by its weight w p. a p is the shortfall attached to p. -/
theorem transport (s : List I) (t : List P)
    (z : I → P → R) (d c : I → R) (w a : P → R)
    (nn : ∀ i p, 0 ≤ z i p) (cc : ∀ i, 0 ≤ c i) (aa : ∀ p, 0 ≤ a p)
    (row : ∀ i, tot t (z i) = d i)
    (col : ∀ p, tot s (fun i => z i p) = w p)
    (support : ∀ i p, z i p ≠ 0 → c i ≤ a p) :
    tot s (fun i => d i*c i*(64+c i)) ≤ tot t (fun p => w p*a p*(64+a p)) := by
  let f := fun i p => (c i*(64+c i))*z i p
  let g := fun i p => (a p*(64+a p))*z i p
  have hit (i) (p) : f i p ≤ g i p := by
    unfold f g
    by_cases e : z i p = 0
    · rw [e]; grind
    have := support i p e
    have h := mul_nonneg (show 0 ≤ a p-c i by grind)
      (show 0 ≤ 64+a p+c i by have := cc i; have := aa p; grind)
    exact mul_le_mul_of_nonneg_right (by grind) (nn i p)
  have l (i) : tot t (f i) = d i*c i*(64+c i) := by
    unfold f
    rw [tot_mul,row]
    grind
  have r (p) : tot s (fun i => g i p) = w p*a p*(64+a p) := by
    unfold g
    rw [tot_mul,col]
    grind
  have e := tot_mono s (fun i => tot t (f i)) (fun i => tot t (g i))
    (fun i => tot_mono t _ _ (hit i))
  rw [tot_flip s t g] at e
  simp only [l,r] at e
  exact e

/-- Uniform estimate for the thirteen odd primes below 47.
    The price is 64*w*a*(1+a/64), with a = max(0,11-w).
    Above the truncation point and at the two free columns, a=0. -/
theorem price_small {w a : R} (hw : 0 ≤ w) (ha : 0 ≤ a)
    (sum : w+a = 11) : 4*(w*a*(64+a)) ≤ 121*75 := by
  have t := mul_nonneg (mul_nonneg hw ha) (show 0 ≤ 11-a by grind)
  have u := sq_nonneg (a:=w-a)
  have h : (w-a)^2+4*w*a=121 := by
    rw [show (w-a)^2+4*w*a=(w+a)^2 by grind,sum]; grind
  grind

/-- i is floor(64*log₂ p). The bit test is exact because it uses p^64. -/
theorem price_large {w a i : R} (hw : 0 ≤ w) (ha : 0 ≤ a)
    (sum : w+a = 11) (lo : i ≤ 64*w) (hi : 64*w ≤ i+1) :
    64^3*(w*a*(64+a)) ≤ (i+1)*(704-i)*(4800-i) := by
  have e := mul_nonneg (show 0 ≤ i+1-64*w by grind) (mul_nonneg ha
    (show 0 ≤ 64+a by grind))
  have f := mul_nonneg (mul_nonneg (show 0 ≤ i+1 by grind)
    (show 0 ≤ 704-i-64*a by grind)) (show 0 ≤ 64+a by grind)
  have g := mul_nonneg (mul_nonneg (show 0 ≤ i+1 by grind)
    (show 0 ≤ 704-i by grind)) (show 0 ≤ 4800-i-64*(64+a) by grind)
  grind

theorem price_total {small large : R}
    (hs : 4*small ≤ 13*121*75)
    (hl : 64^3*large ≤ 64156770174) :
    small+large ≤ 64*4300 := by grind

#print axioms price_small
#print axioms price_large
#print axioms price_total
theorem coarse {K s : R} (hk : 220 ≤ K) (lo : K ≤ 8*s)
    (trace : 154000*K*s ≤ 29*(5500*s^2+256*K^2)) : 9*K < 10*s := by
  by_cases h : 9*K < 10*s
  · exact h
  have u := mul_nonneg (show 0 ≤ 8*s-K by grind) (show 0 ≤ 9*K-10*s by grind)
  have v := mul_nonneg (show 0 ≤ K by grind) (show 0 ≤ 9*K-10*s by grind)
  have w := mul_pos (show 0 < K by grind) (show 0 < K by grind)
  grind

theorem numeric {m : R} (lo : 9 ≤ 2*m) (hi : 10*m ≤ 171) :
    8600*m+11264 < (220*(21-m)-306)*m^2 := by
  have a := mul_nonneg (show 0 ≤ 2*m-9 by grind) (show 0 ≤ 171-10*m by grind)
  have b := mul_nonneg a (show 0 ≤ 220*m+438 by grind)
  grind

theorem monotone {m μ C D : R} (lo : 9 ≤ 2*m) (order : m ≤ μ) (hc : 0 ≤ C)
    (gap : μ^2*C ≤ 4300*μ+22*D^2) :
    m^2*C ≤ 4300*m+22*D^2 := by
  by_cases h : C*m ≤ 4300
  · have a := mul_le_mul_of_nonneg_left h (show 0 ≤ m by grind)
    have b := sq_nonneg (a:=D)
    grind
  have a := mul_nonneg hc (show 0 ≤ μ by grind)
  have b := mul_nonneg (show 0 ≤ μ-m by grind) (show 0 ≤ C*μ+(C*m-4300) by grind)
  grind

theorem cutoff {K m μ C D : R}
    (hk : 220 ≤ K) (lo : 9 ≤ 2*m) (hi : 10*m ≤ 171) (order : m ≤ μ)
    (hc : 0 ≤ C) (hd : 220*D^2 ≤ 256*K)
    (gap : μ^2*C ≤ 4300*μ + 22*D^2)
    (minor : 21*220 + 20*(K-220) ≤ K*m + 306 + 2*C) : False := by
  have a := monotone lo order hc gap
  have b := numeric lo hi
  have t := mul_le_mul_of_nonneg_right minor (sq_nonneg (a:=m))
  have u := mul_nonneg (show 0 ≤ K-220 by grind)
    (show 0 ≤ 171-10*m by grind)
  have v := mul_nonneg u (sq_nonneg (a:=m))
  have w := mul_nonneg (show 0 ≤ K-220 by grind)
    (mul_nonneg (show 0 ≤ 2*m-9 by grind) (show 0 ≤ 2*m+9 by grind))
  grind

theorem trace_start {K s μ D : R}
    (hk : 220 ≤ K) (hs : 28 ≤ s) (ks : K ≤ 8*s)
    (hd : 220*D^2 ≤ 256*K)
    (mass : 5*s ≤ K*μ)
    (tr : (K*μ)^2 ≤ (s+1)*(K*μ^2+D^2)) : 9*K < 10*s := by
  by_cases h : 9*K < 10*s
  · exact h
  have k0 : 0 ≤ K := by grind
  have s0 : 0 < s := by grind
  have one : 0 ≤ K-s-1 := by grind
  have z := mul_nonneg (show 0 ≤ K*μ-5*s by grind) (show 0 ≤ K*μ+5*s by grind)
  have z1 := mul_nonneg one z
  have z2 := mul_le_mul_of_nonneg_left tr k0
  have z3 := mul_le_mul_of_nonneg_left hd
     (mul_nonneg (show 0 ≤ s+1 by grind) k0)
  have z4 := mul_nonneg (show 0 ≤ s-28 by grind) (show 0 ≤ 5500*s^2+256*K^2 by
    have := sq_nonneg (a:=K)
    have := sq_nonneg (a:=s)
    grind)
  apply coarse hk ks
  by_cases b : 154000*K*s ≤ 29*(5500*s^2+256*K^2)
  · exact b
  have strict := mul_pos s0 (show 0 < 154000*K*s-29*(5500*s^2+256*K^2) by grind)
  grind

/-- logKy denotes K log₂ K and logY denotes log₂(3K²/8).
    theta denotes K log₂(q)/(K-1), m K = log₂(q)-1. -/
theorem minor_step {K m B C logKy logY theta : R}
    (hk : 220 ≤ K) (hi : 10*m ≤ 171)
    (prod : (K-1)*theta = K*(K*m+1))
    (bk : 11*(K-8) ≤ C+B)
    (had : 12*B+2*(K-7) ≤ logKy+42*logY+6*theta)
    (ub : logKy ≤ 220*8+12*(K-220))
    (uy : 64*logY ≤ 64*15+(K-220)) :
    21*220 + 20*(K-220) ≤ K*m + 306 + 2*C := by
  have th : theta ≤ K*m+20 := by
    by_cases h : theta ≤ K*m+20
    · exact h
    have t := mul_pos (show 0 < K-1 by grind) (show 0 < theta-(K*m+20) by grind)
    have u := mul_nonneg (show 0 ≤ K by grind) (show 0 ≤ 171-10*m by grind)
    grind
  grind

/-- The sign columns and the six weighted polynomial columns give an
r-by-r nonzero minor. No completion columns occur in its determinant. -/
theorem actual_minor {K r B logK logY theta : R}
    (card : r ≤ K) (logPos : 2 ≤ logK)
    (had : 12*B + 2*(r-7) ≤ r*logK + 42*logY + 6*theta) :
    12*B + 2*(K-7) ≤ K*logK + 42*logY + 6*theta := by
  have t := mul_nonneg (show 0 ≤ K-r by grind) (show 0 ≤ logK-2 by grind)
  grind

/-- The missing dimensions do not require choosing any completing vectors. -/
theorem deficit (s : List I) (d : I → R) {μ K M D : R}
    (card : tot s (fun _ => (1:R)) = M)
    (mass : tot s d = K*μ)
    (norm : tot s (fun i => d i ^ 2) ≤ K*μ^2 + D^2) :
    tot s (fun i => (μ-d i)^2) + (K-M)*μ^2 ≤ D^2 := by
  have eq : (fun i => (μ-d i)^2) =
      (fun i => μ^2*(1:R) + ((-(2*μ))*d i + d i ^ 2)) := by
    funext i
    grind
  rw [eq, tot_add, tot_add, tot_mul, tot_mul, card, mass]
  grind

theorem cost_padded (s : List I) (c d : I → R) {μ K M D : R}
    (hm : 0 ≤ μ) (mk : M ≤ K)
    (cc : ∀ i, 0 ≤ c i) (cu : ∀ i, c i ≤ 11)
    (budget : tot s (fun i => d i*c i*(64+c i)) ≤ 64*4300)
    (variance : tot s (fun i => (μ-d i)^2) + (K-M)*μ^2 ≤ D^2) :
    μ^2 * (tot s c + 11*(K-M)) ≤ 4300*μ + 22*D^2 := by
  have a := tot_mono s (fun i => 64*μ^2*c i)
    (fun i => μ*(d i*c i*(64+c i))+1408*(μ-d i)^2) (fun i => by
      have := scalar (μ:=μ) (d:=d i) (cc i) (cu i)
      grind)
  rw [tot_mul,tot_add,tot_mul,tot_mul] at a
  have b := mul_le_mul_of_nonneg_left budget hm
  have u := mul_nonneg (show 0 ≤ K-M by grind) (sq_nonneg (a:=μ))
  grind

omit [LE R] [LT R] [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R] in
theorem sum_by_column (s : List I) (t : List P)
    (z : I → P → R) (d : I → R) (w : P → R)
    (row : ∀ i, tot t (z i) = d i)
    (col : ∀ p, tot s (fun i => z i p) = w p) :
    tot s d = tot t w := by
  have h := tot_flip s t z
  simp only [row, col] at h
  exact h

theorem combined {K M r m μ B D ss logK logY theta : R}
    (s : List I) (t : List P)
    (z : I → P → R) (d c : I → R) (w a : P → R)
    (hk : 220 ≤ K) (hs : 28 ≤ ss) (ks : K ≤ 8*ss)
    (hd : 220*D^2 ≤ 256*K)
    (mass : 5*ss ≤ K*m) (hi : 10*m ≤ 171)
    (order : m ≤ μ)
    (tr : (K*μ)^2 ≤ (ss+1)*(K*μ^2+D^2))
    (nn : ∀ i p, 0 ≤ z i p) (cc : ∀ i, 0 ≤ c i) (cu : ∀ i, c i ≤ 11)
    (aa : ∀ p, 0 ≤ a p)
    (row : ∀ i, tot t (z i) = d i)
    (col : ∀ p, tot s (fun i => z i p) = w p)
    (support : ∀ i p, z i p ≠ 0 → c i ≤ a p)
    (prime_cost : tot t (fun p => w p*a p*(64+a p)) ≤ 64*4300)
    (card : tot s (fun _ => (1:R)) = M) (mk : M ≤ K)
    (trace_eq : tot t w = K*μ)
    (norm : tot s (fun i => d i ^ 2) ≤ K*μ^2 + D^2)
    (prod : (K-1)*theta = K*(K*m+1))
    (bk : 11*(M-8) ≤ tot s c+B)
    (rk : r ≤ K) (lg : 2 ≤ logK)
    (had : 12*B+2*(r-7) ≤ r*logK+42*logY+6*theta)
    (ub : K*logK ≤ 220*8+12*(K-220))
    (uy : 64*logY ≤ 64*15+(K-220)) : False := by
  have k0 : 0 ≤ K := by grind
  have cm := mul_le_mul_of_nonneg_left order k0
  have high := trace_start hk hs ks hd (show 5*ss ≤ K*μ by grind) tr
  have lo : 9 ≤ 2*m := by
    by_cases h : 9 ≤ 2*m
    · exact h
    have strict := mul_pos (show 0 < K by grind) (show 0 < 9-2*m by grind)
    grind
  have g := transport s t z d c w a nn cc aa row col support
  have budget : tot s (fun i => d i*c i*(64+c i)) ≤ 64*4300 := by grind
  have tsum := (sum_by_column s t z d w row col).trans trace_eq
  have variance := deficit s d card tsum norm
  have wc := cost_padded s c d (by grind) mk cc cu budget variance
  have total : 0 ≤ tot s c := by
    clear bk wc budget g variance col card tsum norm
    induction s with
    | nil => simp [tot]
    | cons i l ih =>
      simp only [tot,List.map_cons,List.sum_cons] at ih ⊢
      have := cc i
      grind
  have minr := actual_minor rk lg had
  exact cutoff hk lo hi order (by grind) hd wc (minor_step hk hi prod (by grind) minr ub uy)


/-- For the formal project the old determinant already deals with K ≥ 249.
    lnU, tail and ln2 denote log(3K²/(2(K-5))), log(Y)/(K-5),
    and log 2 in the project's formula for windowRate. -/
theorem project_upper {K m lnU tail ln2 : R}
    (hk : 220 ≤ K) (lo : 693 ≤ 1000*ln2)
    (hu : 1000*lnU ≤ 5941) (ht : 1000*tail ≤ 49)
    (upper : 21*(K*m+1)*ln2 ≤ 8600*lnU + 3540 + 2000*tail) :
    10*m ≤ 171 := by
  by_cases h : 10*m ≤ 171
  · exact h
  have x := mul_nonneg (show 0 ≤ K-220 by grind)
    (show 0 ≤ 10*m-171 by grind)
  have u := mul_nonneg (show 0 ≤ 1000*ln2-693 by grind)
    (show 0 ≤ K*m+1 by grind)
  grind

#print axioms project_upper
#print axioms actual_minor
#print axioms transport
#print axioms cost_padded
#print axioms combined
end StrongRudin.SortedSigns
