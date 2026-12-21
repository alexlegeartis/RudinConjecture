import Lean
set_option autoImplicit false
namespace StrongRudin.Quartet.Pilot01211.ReductionWitness

def affine7 (k : Nat) : Bool :=
  let x:=k/7
  let y:=k%7
  decide (y*y%7 = (x*(x+9)*(x+20))%7)
def points7 : List Nat := 49 :: (List.range 49).filter affine7

theorem points7_exact : points7=[49,0,7,15,20,24,25,31,32,35,45,46] := by
  decide +kernel

theorem count7 : points7.length=12 := by decide +kernel

theorem delta_good :
    let Δ := 16*9^2*20^2*(20-9)^2
    Δ%7≠0 ∧ Δ%61≠0 := by decide +kernel

theorem no_32_distinct_points7 (encoding : Nat → Nat)
    (mem : ∀ i<32, encoding i ∈ points7)
    (inj : ∀ i j, i<32 → j<32 → encoding i=encoding j → i=j) : False := by
  have hd : ((List.range 32).map encoding).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    have H : (List.range 32).Pairwise (fun i j => i≠j ∧ i<32 ∧ j<32) := by decide +kernel
    exact H.imp (fun ⟨hne,hi,hj⟩ e => hne (inj _ _ hi hj e))
  have sub : (List.range 32).map encoding ⊆ points7 := by
    intro k hk
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hk
    exact mem i (List.mem_range.mp hi)
  have card := hd.length_le_of_subset sub
  rw [List.length_map,List.length_range,count7] at card
  omega

/-- Exact first return to zero at 32 gives the divisibility used by good reduction. -/
theorem exact_order_32 {α : Type} (orbit : Nat → α) (z : α)
    (period : ∀ n, orbit (n+32)=orbit n)
    (nonzero : ∀ n, 0<n → n<32 → orbit n≠z)
    {N : Nat} (vanishes : orbit N=z) : 32∣N := by
  have red (n : Nat) : orbit n=orbit (n%32) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      by_cases H : n<32
      · rw [Nat.mod_eq_of_lt H]
      · have lt : n-32<n := by omega
        calc
          orbit n=orbit ((n-32)+32) := congrArg orbit (by omega)
          _=orbit (n-32) := period _
          _=orbit ((n-32)%32) := ih _ lt
          _=orbit (n%32) := congrArg orbit (by omega)
  have h := (red N).symm.trans vanishes
  apply Nat.dvd_of_mod_eq_zero
  by_cases h0 : N%32=0
  · exact h0
  · exact False.elim (nonzero _ (by omega) (by omega) h)

/-- If N is the least positive rational annihilator and 32 | N, then
the first 32 multiples of the N/32 subpoint are all different.
The premise about differences is supplied by the group law. -/
theorem subpoint_distinct {α : Type} (orbit : Nat → α) (zero : α) (N : Nat)
    (pos : 0<N) (d : 32∣N)
    (min : ∀ n, 0<n → n<N → orbit n≠zero)
    (cancel : ∀ a b, a≤b → orbit a=orbit b → orbit (b-a)=zero) :
    ∀ i j, i<32 → j<32 → orbit (i*(N/32))=orbit (j*(N/32)) → i=j := by
  have en : 32*(N/32)=N := (Nat.mul_comm ..).trans (Nat.div_mul_cancel d)
  have hp : 0<N/32 := by omega
  intro i j hi hj ee
  by_cases ij : i=j
  · exact ij
  have bad (a b : Nat) (ab : a<b) (hb : b<32)
      (e : orbit (a*(N/32))=orbit (b*(N/32))) : False := by
    have lt := Nat.mul_lt_mul_of_pos_right ab hp
    have bnd := Nat.mul_lt_mul_of_pos_right hb hp
    rw [en] at bnd
    exact min _ (by omega) (by omega) (cancel _ _ (Nat.le_of_lt lt) e)
  by_cases ord : i<j
  · exact False.elim (bad i j ord hj ee)
  · exact False.elim (bad j i (by omega) hi ee.symm)

#print axioms count7
#print axioms no_32_distinct_points7
#print axioms exact_order_32
#print axioms subpoint_distinct
/-- Complete contradiction from explicit bridges; no claim they are yet supplied by Mathlib.
The only injection hypothesis is on rational 32-torsion at 7. -/
theorem no_positive_rational_order
    {Q F : Type} (orbitQ : Nat → Q) (orbit61 : Nat → F) (zQ : Q) (z61 : F)
    (reduce61 : ∀ n, orbitQ n=zQ → orbit61 n=z61)
    (period61 : ∀ n, orbit61 (n+32)=orbit61 n)
    (nonzero61 : ∀ n, 0<n → n<32 → orbit61 n≠z61)
    (cancelQ : ∀ a b, a≤b → orbitQ a=orbitQ b → orbitQ (b-a)=zQ)
    (annMulQ : ∀ N, orbitQ N=zQ → ∀ m, orbitQ (m*N)=zQ)
    (encode7 : Nat → Nat) (mem7 : ∀ n, encode7 n∈points7)
    (inj32 : ∀ a b, orbitQ (32*a)=zQ → orbitQ (32*b)=zQ →
      encode7 a=encode7 b → orbitQ a=orbitQ b)
    {N : Nat} (pos : 0<N) (vanishes : orbitQ N=zQ)
    (min : ∀ n, 0<n → n<N → orbitQ n≠zQ) : False := by
  have div := exact_order_32 orbit61 z61 period61 nonzero61 (reduce61 _ vanishes)
  have en : 32*(N/32)=N := (Nat.mul_comm ..).trans (Nat.div_mul_cancel div)
  have ann (i : Nat) : orbitQ (32*(i*(N/32)))=zQ := by
    rw [Nat.mul_left_comm 32 i, en]
    exact annMulQ N vanishes i
  exact no_32_distinct_points7 (fun i => encode7 (i*(N/32)))
    (fun i _ => mem7 _)
    (fun i j hi hj e => subpoint_distinct orbitQ zQ N pos div min cancelQ
      i j hi hj (inj32 _ _ (ann i) (ann j) e))

#print axioms no_positive_rational_order
end StrongRudin.Quartet.Pilot01211.ReductionWitness
