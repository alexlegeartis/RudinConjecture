import Lean

namespace StrongRudin.UnifiedWindow

private theorem peak (f : Nat → Int) (n : Nat) :
    ∃ j, j≤n ∧ ∀ i≤n, f i≤f j := by
  induction n with
  | zero => exact ⟨0,by omega,fun i h => by rw [show i=0 by omega]; exact Int.le_refl _⟩
  | succ n ih =>
    obtain ⟨j,jb,jmax⟩ := ih
    by_cases b : f (n+1)≤f j
    · refine ⟨j,by omega,fun i ib => ?_⟩
      by_cases eq : i=n+1
      · simpa [eq] using b
      · exact jmax i (by omega)
    · refine ⟨n+1,by omega,fun i ib => ?_⟩
      by_cases eq : i=n+1
      · simp [eq]
      · have := jmax i (by omega); omega

/-- The same argument works for any two-sided span certificate.
Use a global upper span and a lower span for the suffix of each
possible late maximizer. The lower bound is needed nowhere else. -/
theorem of_span_guard {n : Nat → Nat} {K s r U : Nat} {L : Nat → Nat}
    (hK : 0<K)
    (upper : n (K-1) ≤ n 0+U)
    (tail : ∀ j<K, K≤j+r → n j+L (K-j) ≤ n (K-1))
    (late : ∀ j<K, K≤j+r → U<s*j+L (K-j)) :
    ∃ j, j+r<K ∧ ∀ i≤r, n (j+i)≤n j+s*i := by
  let f := fun i : Nat => (n i:Int)-(s*i:Nat)
  obtain ⟨j,jb,jmax⟩ := peak f (K-1)
  have st : n 0+s*j≤n j := by
    have hh := jmax 0 (by omega)
    simp only [f,Nat.mul_zero,Int.natCast_zero,Int.sub_zero] at hh
    omega
  have room : j+r<K := by
    by_cases h : j+r<K
    · exact h
    · exfalso
      have t := tail j (by omega) (by omega)
      have l := late j (by omega) (by omega)
      omega
  refine ⟨j,room,?_⟩
  intro i ib
  have hh := jmax (j+i) (by omega)
  simp only [f,Nat.mul_add,Int.natCast_add] at hh
  omega

def recIndex (h : Nat) : Nat :=
  (3*(h-1)+(if (h-1)%2=0 then 1 else 2))^2/24

def recordTail (h : Nat) : Nat :=
  if h<5 then h-1 else recIndex h

theorem small_check : ∀ K : Fin 22, 9≤K.val →
    ∀ j : Fin 22, j.val<K.val → K.val≤j.val+8 →
      recIndex K.val<12*j.val+recordTail (K.val-j.val) := by decide +kernel

theorem small_window {K : Nat} {n : Nat → Nat} (lo : 9≤K) (hi : K≤21)
    (upper : n (K-1)≤n 0+recIndex K)
    (lower : ∀ j<K, K≤j+8 → n j+recordTail (K-j) ≤ n (K-1)) :
    ∃ j, j+8<K ∧ ∀ i≤8, n (j+i)≤n j+12*i := by
  apply of_span_guard (by omega) upper lower
  intro j jk lj
  exact small_check ⟨K,by omega⟩ lo ⟨j,by omega⟩ jk lj

theorem large_check : ∀ K : Fin 220, 22≤K.val →
    recIndex K.val<89*(K.val-20)+(K.val-1) := by decide +kernel

theorem large_window {K : Nat} {n : Nat → Nat} (lo : 22≤K) (hi : K≤219)
    (upper : n (K-1)≤n 0+recIndex K)
    (lower : ∀ j<K, K≤j+20 → n j+(K-j-1) ≤ n (K-1)) :
    ∃ j, j+20<K ∧ ∀ i≤20, n (j+i)≤n j+90*i := by
  apply of_span_guard (L:=fun h=>h-1) (by omega) upper lower
  intro j jk lj
  have bd := large_check ⟨K,by omega⟩ lo
  change recIndex K<89*(K-20)+(K-1) at bd
  change recIndex K<90*j+(K-j-1)
  omega

#print axioms of_span_guard
#print axioms small_check
#print axioms small_window
#print axioms large_window
end StrongRudin.UnifiedWindow
