import StrongRudin.ThirdShortModel

/-! Integer ingress for the three-column Short argument. The only
external facts concern the actual list and its unsorted prime blocks. -/
namespace StrongRudin.ThirdShortModel

/-- A proof-preserving extension of the K actual coordinates. -/
def extendFin {K : Nat} {α : Type} (dflt : α) (f : Fin K → α) (i : Nat) : α :=
  if hi : i < K then f ⟨i,hi⟩ else dflt

@[simp] theorem extendFin_in {K : Nat} {α : Type} (dflt : α) (f : Fin K → α)
    {i : Nat} (hi : i < K) : extendFin dflt f i = f ⟨i,hi⟩ := by
  simp [extendFin,hi]

def sortBlocks (w : List Nat) : List Nat :=
  w.mergeSort (fun a b => decide (b ≤ a))

theorem sortBlocks_perm (w : List Nat) : (sortBlocks w).Perm w :=
  List.mergeSort_perm _ _

theorem sortBlocks_mem (w : List Nat) (p : Nat) : p ∈ sortBlocks w ↔ p ∈ w :=
  (sortBlocks_perm w).mem_iff

theorem sortBlocks_length (w : List Nat) : (sortBlocks w).length = w.length :=
  (sortBlocks_perm w).length_eq

theorem sortBlocks_prod (w : List Nat) : (sortBlocks w).prod = w.prod :=
  (sortBlocks_perm w).prod_nat

theorem sortBlocks_coprime {w : List Nat} (hw : w.Pairwise Nat.Coprime) :
    (sortBlocks w).Pairwise Nat.Coprime :=
  ((sortBlocks_perm w).pairwise_iff Nat.Coprime.symm).mpr hw

theorem sortBlocks_decreasing {w : List Nat} (hw : w.Pairwise Nat.Coprime)
    (weights : ∀ p ∈ w, 2 ≤ p) :
    (sortBlocks w).Pairwise (fun a b : Nat => b < a) := by
  have ordered : (sortBlocks w).Pairwise (fun a b : Nat => b ≤ a) := by
    have hh := List.pairwise_mergeSort (le := fun a b : Nat => decide (b ≤ a))
      (fun _ _ _ hab hbc => decide_eq_true
        (Nat.le_trans (of_decide_eq_true hbc) (of_decide_eq_true hab)))
      (fun a b => by
        rcases Nat.le_total b a with hl | hl
        · simp [hl]
        · simp [hl]) w
    exact hh.imp (fun h => of_decide_eq_true h)
  apply (ordered.and (sortBlocks_coprime hw)).imp_of_mem
  intro a b ha _ h
  have wgt := weights a ((sortBlocks_mem w a).mp ha)
  obtain ⟨hord,hcop⟩ := h
  have ne : b ≠ a := by
    intro he
    subst b
    have ea := (Nat.coprime_self a).mp hcop
    omega
  omega

/-- Minimal signed integer input. Indices and signs are tied to the same
actual Fin K, and the block order is computed rather than postulated. -/
structure IntSource (K : Nat) where
  N : Nat
  Q : Nat
  a : Int
  b : Int
  n : Fin K → Nat
  x : Fin K → Int
  blocks : List Nat
  sign : Nat → Fin K → Bool
  positive : 0 < Q
  evenQ : 2 ∣ Q
  different : 4*Q ≠ 24
  nonneg : 0 ≤ a
  primitive : Int.gcd a ((4*Q : Nat) : Int) = 1
  inc : ∀ i j : Fin K, i.val < j.val → n i < n j
  xpos : ∀ i, 0 ≤ x i
  hit : ∀ i, (x i)^2 = a+((4*Q : Nat) : Int)*(n i : Int)
  inside : ∀ i, n i < N
  limit : N-1 ≤ ThirdTailSpan.I (K-1)
  prior : ∀ i : Fin K, 4 ≤ i.val → i.val+1 < K → ThirdTailSpan.I i.val ≤ n i
  quadratic : 2*K+8*(N-1) ≤ 3*K*K
  weights : ∀ p ∈ blocks, 2 ≤ p
  pairwise : blocks.Pairwise Nat.Coprime
  total : blocks.prod = Q
  signed : ∀ p ∈ blocks, ∀ i : Fin K,
    (2*(p:Int)) ∣ x i - (if sign p i then (1:Int) else -1)*b

namespace IntSource
variable {K : Nat} (D : IntSource K)

def nNat (i : Nat) : Nat := extendFin 0 D.n i

def xNat (i : Nat) : Nat := extendFin 0 (fun j => (D.x j).toNat) i

def signNat (p i : Nat) : Bool := extendFin false (D.sign p) i

private theorem primitive_nat : Nat.Coprime D.a.toNat (4*D.Q) := by
  have h := D.primitive
  rw [← Int.toNat_of_nonneg D.nonneg, Int.gcd_natCast_natCast] at h
  exact h

private theorem hit_nat (i : Nat) (hi : i<K) :
    (D.xNat i)^2 = D.a.toNat+(4*D.Q)*D.nNat i := by
  simp only [xNat,nNat,extendFin_in _ _ hi]
  apply Int.ofNat_inj.mp
  simp only [Int.natCast_pow,Int.natCast_add,Int.natCast_mul,Int.toNat_of_nonneg D.nonneg,
    Int.toNat_of_nonneg (D.xpos ⟨i,hi⟩)]
  simpa only [Int.natCast_mul] using D.hit ⟨i,hi⟩

private theorem div_two_of_twice_dvd {p d : Nat} (h : (2*p) ∣ d) : p ∣ d/2 := by
  obtain ⟨z,hz⟩ := h
  exact ⟨z, by rw [hz,Nat.mul_assoc]; omega⟩

private theorem half_nat {p i j : Nat} (hp : p ∈ D.blocks)
    (hij : i<j) (hj : j<K) (same : D.signNat p i = D.signNat p j) :
    p ∣ (D.xNat j-D.xNat i)/2 := by
  have hi : i<K := by omega
  let u : Fin K := ⟨i,hi⟩
  let v : Fin K := ⟨j,hj⟩
  have sameFin : D.sign p u = D.sign p v := by
    simpa only [signNat,extendFin_in _ _ hi,extendFin_in _ _ hj,u,v] using same
  have s₁ := D.signed p hp u
  have s₂ := D.signed p hp v
  rw [sameFin] at s₁
  have dd := Int.dvd_sub s₂ s₁
  have ef : (D.x v-(if D.sign p v then (1:Int) else -1)*D.b) -
      (D.x u-(if D.sign p v then (1:Int) else -1)*D.b) = D.x v-D.x u := by omega
  rw [ef] at dd
  have ci : (D.xNat i : Int) = D.x u := by
    rw [xNat,extendFin_in _ _ hi, Int.toNat_of_nonneg (D.xpos u)]
  have cj : (D.xNat j : Int) = D.x v := by
    rw [xNat,extendFin_in _ _ hj, Int.toNat_of_nonneg (D.xpos v)]
  by_cases he : D.xNat i ≤ D.xNat j
  · apply div_two_of_twice_dvd
    apply Int.ofNat_dvd.mp
    rw [Int.natCast_mul, Int.ofNat_sub he, cj, ci]
    exact dd
  · have zero : D.xNat j-D.xNat i = 0 := by omega
    rw [zero,Nat.zero_div]
    exact Nat.dvd_zero p

/-- The actual integer columns produce the existing natural Data model.
This proves half-gaps, strict decreasing order, all range casts, and the
quadratic bound rather than supplying them as additional hypotheses. -/
def toData : Data K where
  Q := D.Q
  a := D.a.toNat
  n := D.nNat
  x := D.xNat
  w := sortBlocks D.blocks
  s := D.signNat
  positive := D.positive
  evenQ := D.evenQ
  different := D.different
  primitive := D.primitive_nat
  inc := by
    intro i hi
    have hil : i<K := by omega
    simp only [nNat,extendFin_in _ _ hil,extendFin_in _ _ hi]
    exact D.inc ⟨i,hil⟩ ⟨i+1,hi⟩ (Nat.lt_succ_self i)
  hit := D.hit_nat
  upper := by
    intro i hi
    have h := D.inside ⟨i,hi⟩
    simp only [nNat,extendFin_in _ _ hi]
    exact Nat.le_trans (by omega) D.limit
  prior := by
    intro i h4 hnext
    have hi : i<K := by omega
    simpa only [nNat,extendFin_in _ _ hi] using D.prior ⟨i,hi⟩ h4 hnext
  quadratic := by
    by_cases hK : 0<K
    · have hk : K-1<K := by omega
      have hh := D.inside ⟨K-1,hk⟩
      have hdiff : D.nNat (K-1)-D.nNat 0 ≤ D.N-1 := by
        simp only [nNat,extendFin_in _ _ hk,extendFin_in _ _ hK]
        omega
      have := Nat.mul_le_mul_left 8 hdiff
      have := D.quadratic
      omega
    · have hz : K=0 := by omega
      simp [hz]
  weights := fun p h => D.weights p ((sortBlocks_mem _ _).mp h)
  pairwise := sortBlocks_coprime D.pairwise
  decreasing := sortBlocks_decreasing D.pairwise D.weights
  total := (sortBlocks_prod _).trans D.total
  same_half := fun p hp i j hij hj same => D.half_nat ((sortBlocks_mem _ _).mp hp) hij hj same

@[simp] theorem toData_block_count : D.toData.w.length = D.blocks.length :=
  sortBlocks_length D.blocks

end IntSource
end StrongRudin.ThirdShortModel

