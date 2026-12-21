import Std
namespace StrongRudin.SortedSigns
private theorem peak (f : Nat → Int) (a t : Nat) (ha : a≤t) :
    ∃ j, a≤j ∧ j≤t ∧ ∀ i, a≤i → i≤t → f i ≤ f j := by
  induction t with
  | zero => exact ⟨0,ha,by omega,fun i _ hi => by rw [show i=0 by omega]; exact Int.le_refl _⟩
  | succ t ih =>
    by_cases e : a=t+1
    · exact ⟨a,by omega,ha,fun i h hi => by rw [show i=a by omega]; exact Int.le_refl _⟩
    obtain ⟨j,hj,bj,best⟩ := ih (by omega)
    by_cases u : f (t+1)≤f j
    · refine ⟨j,hj,by omega,?_⟩
      intro i ai ti
      by_cases eq : i=t+1
      · rw [eq]; exact u
      exact best i ai (by omega)
    refine ⟨t+1,ha,by omega,?_⟩
    intro i ai ti
    by_cases eq : i=t+1
    · rw [eq]; exact Int.le_refl _
    have := best i ai (by omega)
    omega

def recordIndex (k : Nat) : Nat :=
  (3*(k-1)+(if (k-1)%2=0 then 1 else 2))^2 / 24


theorem endpoint {K : Nat} (lo : 22 ≤ K) (hi : K ≤ 219) :
    recordIndex K < 89*(K-20)+(K-1) := by
  have check : ∀ k : Fin 220, 22 ≤ k.val →
      recordIndex k.val < 89*(k.val-20)+(k.val-1) := by decide +kernel
  exact check ⟨K,by omega⟩ lo

theorem window90 {n : Nat → Nat} {K : Nat}
    (lo : 22 ≤ K) (hi : K ≤ 219)
    (inc : ∀ i j, i < j → j < K → n i < n j)
    (span : n (K-1) ≤ n 0 + recordIndex K) :
    ∃ j, j+20<K ∧ n (j+20)-n j ≤ 1800 ∧
      ∀ i, i≤20 → n (j+i)-n j ≤ 90*i := by
  let f := fun i : Nat => (n i : Int) - 90*(i:Int)
  obtain ⟨j,_,hj,top⟩ := peak f 0 (K-1) (by omega)
  have low := top 0 (by omega) (by omega)
  have mono : ∀ i, j ≤ i → i ≤ K-1 → n j+i ≤ n i+j := by
    intro i
    induction i with
    | zero => intro h _; rw [show j=0 by omega]; omega
    | succ i ih =>
      intro a b
      by_cases z : j=i+1
      · rw [z]; omega
      have := ih (by omega) (by omega)
      have := inc i (i+1) (by omega) (by omega)
      omega
  have room : j+20 < K := by
    have h := mono (K-1) hj (by omega)
    have t := endpoint lo hi
    unfold f at low
    omega
  have front : ∀ i, i ≤ 20 → n (j+i) - n j ≤ 90*i := by
    intro i hi
    have h := top (j+i) (by omega) (by omega)
    unfold f at h
    omega
  exact ⟨j,room,front 20 (by decide),front⟩

#print axioms window90
end StrongRudin.SortedSigns
