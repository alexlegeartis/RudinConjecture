import Std
namespace StrongRudin.RepeatedDistance

def total (f : Nat → Nat) : Nat → Nat
 | 0 => 0
 | n+1 => total f n + f n

theorem mono {f g : Nat → Nat} {n : Nat} (h : ∀ i, i<n → f i ≤ g i) :
    total f n ≤ total g n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [total,total]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

theorem add (f g : Nat → Nat) (n : Nat) :
    total (fun i => f i + g i) n = total f n + total g n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [total,ih]; omega

theorem const (c n : Nat) : total (fun _ => c) n = n*c := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total,ih,Nat.succ_mul]

theorem scale (c n : Nat) (f : Nat → Nat) :
    total (fun i => c * f i) n = c * total f n := by
  induction n with
  | zero => simp [total]
  | succ n ih => simp only [total,ih,Nat.mul_add]

theorem swap (f : Nat → Nat → Nat) (m n : Nat) :
    total (fun i => total (f i) n) m = total (fun j => total (fun i => f i j) m) n := by
  induction n with
  | zero => simp [total,const]
  | succ n ih => simp only [total,add,ih]

def weight (D x : Nat) := D-x
def tally (x d : Nat) := if x=d then 1 else 0

theorem weight_expand (x D : Nat) (pos : 0<x) :
    total (fun i => weight D (i+1) * tally x (i+1)) D = weight D x := by
  suffices aux : ∀ n, total (fun i => weight D (i+1) * tally x (i+1)) n =
      if x≤n then weight D x else 0 by
    rw [aux]; unfold weight; split <;> omega
  intro n
  induction n with
  | zero => simp [total,show ¬ x≤0 by omega]
  | succ n ih =>
    rw [total,ih]
    by_cases e : x=n+1
    · subst x; simp [tally]; omega
    · simp only [tally,if_neg e,Nat.mul_zero,Nat.add_zero]
      split <;> split <;> first | rfl | omega

theorem twice (D : Nat) :
    total (fun i => weight D (i+1) * 2) D = D*(D-1) := by
  suffices aux : ∀ k, k≤D → total (fun i => weight D (i+1)*2) k + k*(k+1) = 2*k*D by
    have h := aux D (by omega)
    unfold weight at *
    cases D with
    | zero => rfl
    | succ D => rw [Nat.succ_sub_one]; grind
  intro k
  induction k with
  | zero => simp [total]
  | succ k ih =>
    intro hk
    specialize ih (by omega)
    rw [total,weight]
    have e : D-(k+1)+(k+1)=D := by omega
    grind

theorem telescopes (n : Nat → Nat) (j k : Nat) :
    total (fun i => n (i+j)) k + total n j = total (fun i => n (i+k)) j + total n k := by
  have shift (a b : Nat) :
      total (fun i => n (i+a)) b + total n a = total n (b+a) := by
    induction b with
    | zero => simp [total]
    | succ b ih =>
      rw [Nat.succ_add]; simp only [total]
      omega
  rw [shift,shift,Nat.add_comm k j]

def byRank (K : Nat) (f : Nat → Nat → Nat) (j : Nat) :=
  total (fun i => f i (j+1)) (K-(j+1))
def mass (K r : Nat) (f : Nat → Nat → Nat) := total (byRank K f) r
def gap (n : Nat → Nat) (i j : Nat) := n (i+j)-n i
def count (n : Nat → Nat) (K r d : Nat) :=
  mass K r (fun i j => tally (gap n i j) d)

theorem row_bound {n : Nat → Nat} {K L j : Nat}
    (bd : ∀ i, i<K → n i ≤ L)
    (inc : ∀ i h, i<h → h<K → n i < n h) (hj : j<K) (D : Nat) :
    (K-j)*D ≤ total (fun i => weight D (gap n i j)) (K-j) + j*L := by
  have hh : total (fun _ => D) (K-j) + total n (K-j) ≤
      total (fun i => weight D (gap n i j)) (K-j) +
      total (fun i => n (i+j)) (K-j) := by
    rw [← add,← add]
    apply mono
    intro i hi
    have tle : n i ≤ n (i+j) := by
      by_cases e : j=0
      · subst j; exact Nat.le_refl _
      exact Nat.le_of_lt (inc _ _ (by omega) (by omega))
    unfold weight gap; omega
  rw [const] at hh
  have h := telescopes n j (K-j)
  have t : total (fun i => n (i+(K-j))) j ≤ total (fun _ => L) j :=
    mono (fun i hi => bd _ (by omega))
  rw [const] at t
  omega

theorem expand_mass {n : Nat → Nat} {K r : Nat}
    (inc : ∀ i h, i<h → h<K → n i < n h) (D : Nat) :
    mass K r (fun i j => weight D (gap n i j)) =
    total (fun k => weight D (k+1) * count n K r (k+1)) D := by
  have byrow (j : Nat) : byRank K (fun i t => weight D (gap n i t)) j =
      total (fun k => weight D (k+1) *
        byRank K (fun i t => tally (gap n i t) (k+1)) j) D := by
    unfold byRank
    simp only [← scale]
    rw [swap]
    apply Nat.le_antisymm <;> apply mono <;> intro i hi
    · have g := inc i (i+(j+1)) (by omega) (by omega)
      exact Nat.le_of_eq (weight_expand (gap n i (j+1)) D (by unfold gap; omega)).symm
    · have g := inc i (i+(j+1)) (by omega) (by omega)
      exact Nat.le_of_eq (weight_expand (gap n i (j+1)) D (by unfold gap; omega))
  unfold count mass
  rw [funext byrow]
  rw [swap]
  simp only [scale]

def supply (K r D : Nat) := total (fun j => (K-(j+1))*D) r
def cost (L r : Nat) := total (fun j => (j+1)*L) r

theorem triple_pigeonhole {n : Nat → Nat} {K L r D : Nat}
    (bd : ∀ i, i<K → n i ≤ L)
    (inc : ∀ i h, i<h → h<K → n i < n h) (hr : r<K)
    (win : D*(D-1) + cost L r < supply K r D) :
    ∃ d, 1≤d ∧ d<D ∧ 3 ≤ count n K r d := by
  have low : supply K r D ≤ mass K r (fun i j => weight D (gap n i j)) + cost L r := by
    unfold supply cost mass
    rw [← add]
    exact mono fun j hj => row_bound (j:=j+1) bd inc (by omega) D
  rw [expand_mass inc D] at low
  apply Classical.byContradiction
  intro no
  have high : total (fun k => weight D (k+1) * count n K r (k+1)) D ≤
      total (fun k => weight D (k+1) * 2) D := by
    apply mono
    intro k hk
    by_cases e : k+1=D
    · simp [weight,e]
    apply Nat.mul_le_mul_left
    apply Nat.le_of_not_lt
    intro lt
    exact no ⟨k+1,by omega,by omega,lt⟩
  rw [twice] at high
  omega

def record (k : Nat) : Nat :=
  (3*(k-1)+(if (k-1)%2=0 then 1 else 2))^2 / 24

def reach (K : Nat) := if K<61 then 6 else 4
def limit (K : Nat) := if K<61 then 3*K-10 else min 385 (2*K-5)

set_option maxRecDepth 50000 in
theorem common_distance {n : Nat → Nat} {K : Nat} (hk : 47≤K) (top : K≤248)
    (bd : ∀ i, i<K → n i ≤ record K)
    (inc : ∀ i h, i<h → h<K → n i < n h) :
    ∃ d, 1≤d ∧ d≤384 ∧ 3 ≤ count n K (reach K) d := by
  have ok : ∀ k : Fin 249, 47≤k.val →
      limit k.val*(limit k.val-1) + cost (record k.val) (reach k.val) <
        supply k.val (reach k.val) (limit k.val) := by
    decide +kernel
  have cap : limit K ≤ 385 := by unfold limit; split <;> omega
  obtain ⟨d,h1,h2,h3⟩ := triple_pigeonhole bd inc (by unfold reach; split <;> omega : reach K < K)
    (ok ⟨K,by omega⟩ hk)
  change d < limit K at h2
  exact ⟨d,h1,by omega,h3⟩

#print axioms common_distance

end StrongRudin.RepeatedDistance
