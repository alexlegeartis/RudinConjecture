import Lean

namespace StrongRudin.SmallStepPeriods

def residues (q b : Nat) : List Nat :=
  (List.range q).filter fun x => decide (x^2%q=b)

def enumerate (q : Nat) (l : List Nat) (i : Nat) : Nat :=
  q*(i/l.length)+(l[i%l.length]?).getD 0

private theorem residue_mem {q b r : Nat} (hq : 0<q) (hr : r^2%q=b) :
    r%q∈residues q b := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr (Nat.mod_lt _ hq),?_⟩
  apply decide_eq_true
  rw [Nat.pow_two,←Nat.mul_mod,←Nat.pow_two,hr]

private theorem entry_lt {q b i : Nat} (hi : i < (residues q b).length) :
    (residues q b)[i] < q := by
  have H := List.getElem_mem (l:=residues q b) hi
  exact List.mem_range.mp (List.mem_filter.mp H).1

theorem enumerate_strict {q b j k : Nat} (pos : 0<(residues q b).length)
    (lt : j<k) : enumerate q (residues q b) j < enumerate q (residues q b) k := by
  let l := residues q b
  change 0<l.length at pos
  have jl := Nat.mod_lt j pos
  have kl := Nat.mod_lt k pos
  have cmp := Nat.div_le_div_right (Nat.le_of_lt lt) (c:=l.length)
  change j/l.length≤k/l.length at cmp
  have je := Nat.mod_add_div j l.length
  have ke := Nat.mod_add_div k l.length
  have p : l.Pairwise (·<·) := List.pairwise_lt_range.filter _
  change q*(j/l.length)+(l[j%l.length]?).getD 0 < q*(k/l.length)+(l[k%l.length]?).getD 0
  rw [List.getElem?_eq_getElem jl,List.getElem?_eq_getElem kl]
  change q*(j/l.length)+l[j%l.length] < q*(k/l.length)+l[k%l.length]
  by_cases same : j/l.length=k/l.length
  · rw [same] at je ⊢
    have ord := List.pairwise_iff_getElem.mp p _ _ jl kl (by omega)
    omega
  · have s : j/l.length+1 ≤ k/l.length := by omega
    have mul := Nat.mul_le_mul_left q s
    rw [Nat.mul_add, Nat.mul_one] at mul
    have v := entry_lt (q:=q) (b:=b) jl
    change l[j%l.length]<q at v
    omega

def rank (q b r : Nat) : Nat :=
  let l := residues q b
  l.idxOf (r%q)+l.length*(r/q)

theorem enumerate_rank {q b r : Nat} (hq : 0<q) (hr : r^2%q=b) :
    enumerate q (residues q b) (rank q b r) = r := by
  let l := residues q b
  let i := l.idxOf (r%q)
  have hi : i<l.length := List.idxOf_lt_length_of_mem (residue_mem hq hr)
  have ln : 0<l.length := by omega
  change q*((i+l.length*(r/q))/l.length)+
    (l[(i+l.length*(r/q))%l.length]?).getD 0 = r
  rw [Nat.add_mul_div_left _ _ ln,Nat.div_eq_of_lt hi,Nat.zero_add,
    Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hi,List.getElem?_eq_getElem hi,
    List.getElem_idxOf hi]
  simpa [Nat.add_comm] using Nat.div_add_mod r q

theorem rank_strict {q b r s : Nat} (hq : 0<q) (hr : r^2%q=b) (hs : s^2%q=b)
    (lt : r<s) : rank q b r < rank q b s := by
  have hn : 0<(residues q b).length := by
    have := List.idxOf_lt_length_of_mem (residue_mem hq hr)
    omega
  by_cases yes : rank q b r < rank q b s
  · exact yes
  · have le : rank q b s≤rank q b r := by omega
    rcases Nat.lt_or_eq_of_le le with less|same
    · have contra := enumerate_strict hn less
      rw [enumerate_rank hq hs, enumerate_rank hq hr] at contra
      omega
    · have contra := congrArg (enumerate q (residues q b)) same
      rw [enumerate_rank hq hs, enumerate_rank hq hr] at contra
      omega

theorem enumerate_shift {q b i j : Nat} (h : 0<(residues q b).length) :
    enumerate q (residues q b) (i+(residues q b).length*j) =
      q*j+enumerate q (residues q b) i := by
  unfold enumerate
  rw [Nat.add_mul_div_left _ _ h,Nat.add_mul_mod_self_left,Nat.mul_add]
  omega

/-- The gap in squares of any k distinct increasing roots in a
congruence class is minimized within the first period at the same
starting rank. -/
theorem gap_from_period {q b k : Nat} (hq : 0<q) (hk : 0<k) (x : Nat → Nat)
    (inc : ∀ i, i+1<k → x i < x (i+1))
    (hr : ∀ i, i<k → (x i)^2%q=b) :
    ∃ i, i < (residues q b).length ∧
      (enumerate q (residues q b) (i+(k-1)))^2 -
        (enumerate q (residues q b) i)^2 ≤ x (k-1)^2-x 0^2 := by
  let l := residues q b
  let i := l.idxOf (x 0%q)
  have hi : i<l.length := List.idxOf_lt_length_of_mem (residue_mem hq (hr 0 hk))
  have hn : 0<l.length := by omega
  refine ⟨i,hi,?_⟩
  have rank_le : ∀ j, j<k → rank q b (x 0)+j≤rank q b (x j) := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj
      have lt := rank_strict hq (hr j (by omega)) (hr (j+1) hj) (inc j hj)
      have z := ih (by omega)
      omega
  have monotone {j k : Nat} (le : j≤k) : enumerate q l j≤enumerate q l k := by
    rcases Nat.lt_or_eq_of_le le with ht|rfl
    · exact Nat.le_of_lt (enumerate_strict hn ht)
    · exact Nat.le_refl _
  let a := enumerate q l i
  let d := enumerate q l (i+(k-1))
  have ad : a≤d := monotone (by omega)
  let shift := q*(x 0/q)
  have x0 : x 0 = shift+a := by
    rw [← enumerate_rank hq (hr 0 hk),show rank q b (x 0)=i+l.length*(x 0/q) by rfl,
      enumerate_shift hn]
  have low : shift+d ≤ x (k-1) := by
    have m := monotone (rank_le (k-1) (by omega))
    rw [enumerate_rank hq (hr (k-1) (by omega))] at m
    have e : rank q b (x 0)+(k-1)= (i+(k-1))+l.length*(x 0/q) := by
      change i+l.length*(x 0/q)+(k-1)=(i+(k-1))+l.length*(x 0/q)
      omega
    rw [e,enumerate_shift hn] at m
    exact m
  have sq := Nat.pow_le_pow_left low 2
  have ad' : a^2≤d^2 := Nat.pow_le_pow_left ad 2
  have h : d^2+(shift+a)^2 ≤ (shift+d)^2+a^2 := by
    have z := Nat.mul_le_mul_left (2*shift) ad
    grind
  change d^2-a^2≤x (k-1)^2-x 0^2
  rw [x0]
  omega

end StrongRudin.SmallStepPeriods

#print axioms StrongRudin.SmallStepPeriods.gap_from_period
