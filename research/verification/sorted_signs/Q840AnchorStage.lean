import Lean

namespace StrongRudin.Recorded1578
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

def actual21 : List Nat :=
  [0,37,57,154,179,220,332,387,455,488,519,564,635,1053,1168,1235,1284,1463,1576,1598,1797]

theorem actual21_control :
    actual21.length=21 ∧ actual21.zipIdx.all (fun t => decide (t.1≤90*t.2))=true ∧
    ∀ x ∈ actual21, ∃ y : Nat, y*y = 961+840*x := by
  refine ⟨by decide, by decide, ?_⟩
  intro x hx
  have hc : actual21.all (fun t => (961+840*t).sqrt*(961+840*t).sqrt==961+840*t)=true :=
    by decide +kernel
  exact ⟨(961+840*x).sqrt, beq_iff_eq.mp (List.all_eq_true.mp hc x hx)⟩

theorem no_extra1578_in_840 : (1151:Nat)^2 < 961+840*1578 ∧ 961+840*1578 < 1152^2 :=
  by decide +kernel

def phases : Array Nat :=
  #[11,31,59,101,109,151,179,199,221,241,269,311,319,361,389,409,
    431,451,479,521,529,571,599,619,641,661,689,731,739,781,809,829]

def u (i : Nat) : Nat := 840*(i/32) + phases[i%32]!

def recordIndex (k : Nat) : Nat :=
  (3*(k-1)+(if (k-1)%2=0 then 1 else 2))^2 / 24

private theorem phases_data :
    phases.toList = (List.range 840).filter (fun r => (r*r)%840==121) :=
  by decide +kernel

private theorem lookup_data :
    (∀ i : Fin 32, phases[i.val]! < 840) ∧
    (∀ i j : Fin 32, i.val<j.val → phases[i.val]! < phases[j.val]!) := by decide +kernel

private theorem lookup_mem {x : Nat} (hx : x*x%840=121) : ∃ i, u i=x := by
  let r := x%840
  have hr : r<840 := Nat.mod_lt _ (by decide)
  have hs : r*r%840=121 := (Nat.mul_mod x x 840).symm.trans hx
  have mem : r∈phases.toList := by
    rw [phases_data]
    exact List.mem_filter.mpr ⟨List.mem_range.mpr hr,beq_iff_eq.mpr hs⟩
  obtain ⟨j,hj,val⟩ := List.getElem_of_mem mem
  have h32 : j<32 := by simpa [phases] using hj
  have eqv : phases[j]! = r := by
    rw [getElem!_pos phases j (by simpa [phases] using h32)]
    exact (Array.getElem_toList hj).symm.trans val
  refine ⟨32*(x/840)+j,?_⟩
  have dq : (32*(x/840)+j)/32=x/840 := by omega
  have dr : (32*(x/840)+j)%32=j := by omega
  rw [u,dq,dr,eqv]
  simpa [r,Nat.add_comm] using Nat.mod_add_div x 840

private theorem u_strict {i j : Nat} (h : i<j) : u i < u j := by
  have hi := lookup_data.1 ⟨i%32, Nat.mod_lt _ (by decide)⟩
  have hj := lookup_data.1 ⟨j%32, Nat.mod_lt _ (by decide)⟩
  have a : i/32 ≤ j/32 := by omega
  by_cases e : i/32=j/32
  · have b : i%32<j%32 := by omega
    have c := lookup_data.2 ⟨i%32,Nat.mod_lt _ (by decide)⟩
      ⟨j%32,Nat.mod_lt _ (by decide)⟩ b
    simp only at c
    unfold u
    omega
  · unfold u
    simp only at hi hj
    omega

private theorem u_shift (i z : Nat) : u (32*z+i)=840*z+u i := by
  unfold u
  rw [show (32*z+i)/32=z+i/32 by omega,
      show (32*z+i)%32=i%32 by omega, Nat.mul_add, Nat.add_assoc]

private theorem four_finite :
    ∀ r : Fin 32, u r.val+90 ≤ u (r.val+4) := by decide +kernel

private theorem four (j : Nat) : u j+90 ≤ u (j+4) := by
  let r := j%32
  let z := j/32
  have h : j=32*z+r := by omega
  have h' : j+4=32*z+(r+4) := by omega
  have a : u j = 840*z+u r := (congrArg u h).trans (u_shift r z)
  have b : u (j+4)=840*z+u (r+4) := (congrArg u h').trans (u_shift (r+4) z)
  have c := four_finite ⟨r,Nat.mod_lt _ (by decide)⟩
  simp only at c
  omega

private theorem many_fours (j c : Nat) : u j+90*c ≤ u (j+4*c) := by
  induction c with
  | zero => simp
  | succ c ih =>
      have h := four (j+4*c)
      rw [show j+4*(c+1)=j+4*c+4 by omega]
      omega

private theorem benchmark_le (K : Nat) : 840*recordIndex K ≤315*(K*K) := by
  let b := 3*(K-1)+(if (K-1)%2=0 then 1 else 2)
  by_cases zero : K=0
  · subst K
    decide
  have h : b≤3*K := by
    unfold b
    split <;> omega
  have h₂ := Nat.mul_le_mul h h
  have h₃ : 24*(b*b/24)≤b*b := Nat.mul_div_le _ _
  have c : 35*((3*K)*(3*K))=315*(K*K) := by
    change 35*((3*K)*(3*K))=(35*3*3)*(K*K)
    ac_rfl
  have e : recordIndex K=b*b/24 := by simp only [recordIndex,b,Nat.pow_two]
  calc
    840*recordIndex K = 35*(24*(b*b/24)) := by omega
    _ ≤ 35*(b*b) := Nat.mul_le_mul_left _ h₃
    _ ≤ 35*((3*K)*(3*K)) := Nat.mul_le_mul_left _ h₂
    _ =315*(K*K) := c

/-- This part needs no upper bound on K. Four consecutive root gaps
cost at least 90, enough to beat the benchmark for K≥20. -/
theorem q840_phase_gap {j K : Nat} (lo : 20≤K) :
    u j*u j + 840*recordIndex K < u (j+K-1)*u (j+K-1) := by
  let c := (K-1)/4
  have h₁ : 18*K≤90*c := by omega
  have h₂ : j+4*c≤j+K-1 := by omega
  have h₃ : u (j+4*c)≤u (j+K-1) := by
    rcases Nat.lt_or_eq_of_le h₂ with h|h
    · exact Nat.le_of_lt (u_strict h)
    · simp [h]
  have h₄ := many_fours j c
  have gap : u j+18*K≤u (j+K-1) := by omega
  have sqgap := Nat.mul_le_mul gap gap
  have e : (18*K)*(18*K)=324*(K*K) := by
     change (18*K)*(18*K)=(18*18)*(K*K)
     ac_rfl
  have vv : 315*(K*K)<324*(K*K) :=
    Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos (by omega) (by omega))
  have hb := benchmark_le K
  have hq : 840*recordIndex K<(18*K)*(18*K) := by omega
  simp only [Nat.mul_add,Nat.add_mul] at sqgap
  omega

private theorem grow_index {f : Nat → Nat} {K : Nat}
    (inc : ∀ i, i+1<K → f i < f (i+1)) :
    ∀ j, j<K → f 0+j ≤ f j := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
      intro h
      have k := ih (by omega)
      have t := inc j h
      omega

/-- Any K ordered nonnegative square roots in the same q=840 residue
class have total index span strictly larger than the record benchmark. -/

private theorem one_finite : ∀ r : Fin 32, u r.val+8≤u (r.val+1) := by decide +kernel

private theorem one (j : Nat) : u j+8≤u (j+1) := by
  let r := j%32
  let z := j/32
  have h : j=32*z+r := by omega
  have h' : j+1=32*z+(r+1) := by omega
  have a : u j = 840*z+u r := (congrArg u h).trans (u_shift r z)
  have b : u (j+1)=840*z+u (r+1) := (congrArg u h').trans (u_shift (r+1) z)
  have c := one_finite ⟨r,Nat.mod_lt _ (by decide)⟩
  simp only at c
  omega

private theorem many_ones (j c : Nat) : u j+8*c≤u (j+c) := by
  induction c with
  | zero => simp
  | succ c ih =>
      have h := one (j+c)
      rw [show j+(c+1)=j+c+1 by omega]
      omega

/-- Strong enough for the project's literal Anchor quadratic test
in the whole range K≥13, without an upper K restriction. -/
theorem q840_phase_quadratic {j K : Nat} (lo : 13≤K) :
    u j*u j + 315*(K*K) < u (j+K-1)*u (j+K-1) := by
  let c := (K-1)/4
  let r := (K-1)%4
  have h : j+K-1=j+4*c+r := by omega
  have cut : 18*K≤90*c+8*r := by omega
  have h₁ := many_fours j c
  have h₂ := many_ones (j+4*c) r
  have gap : u j+18*K≤u (j+K-1) := by rw [h]; omega
  have sq := Nat.mul_le_mul gap gap
  have e : (18*K)*(18*K)=324*(K*K) := by
    change (18*K)*(18*K)=(18*18)*(K*K)
    ac_rfl
  have vv : 315*(K*K)<324*(K*K) :=
    Nat.mul_lt_mul_of_pos_right (by decide) (Nat.mul_pos (by omega) (by omega))
  simp only [Nat.mul_add,Nat.add_mul] at sq
  omega

theorem q840_no_anchor_quadratic {root n : Nat → Nat} {K A : Nat}
    (lo : 13≤K) (hA : A%840=121)
    (inc : ∀ i, i+1<K → n i<n (i+1))
    (values : ∀ i<K, root i*root i=A+840*n i)
    (span : 8*(n (K-1)-n 0) ≤ 3*K*K-2*K) : False := by
  have res (i : Nat) (h : i<K) : root i*root i%840=121 := by
    rw [values i h,Nat.add_mul_mod_self_left,hA]
  have idx : ∀ i, i<K → ∃ j, u j=root i :=
    fun i h => lookup_mem (res i h)
  let f (i : Nat) : Nat := if h : i<K then Classical.choose (idx i h) else 0
  have hf (i : Nat) (h : i<K) : u (f i)=root i := by
    unfold f
    rw [dif_pos h]
    exact Classical.choose_spec (idx i h)
  have fn (i : Nat) (h : i+1<K) : f i<f (i+1) := by
    have left := values i (by omega)
    have right := values (i+1) h
    have hd := inc i h
    have less : root i*root i < root (i+1)*root (i+1) := by omega
    have inv : root i < root (i+1) := by
      apply Nat.lt_of_not_ge
      intro le
      exact (Nat.not_lt_of_ge (Nat.mul_le_mul le le)) less
    apply Nat.lt_of_not_ge
    intro le
    have fu : u (f (i+1)) ≤ u (f i) := by
      rcases Nat.lt_or_eq_of_le le with e|e
      · exact Nat.le_of_lt (u_strict e)
      · simp [e]
    rw [hf (i+1) h,hf i (by omega)] at fu
    omega
  have h01 := grow_index fn (K-1) (by omega)
  have hs := q840_phase_quadratic (j:=f 0) lo
  have hlast : u (f 0+K-1) ≤ u (f (K-1)) := by
    rcases Nat.lt_or_eq_of_le (show f 0+K-1≤f (K-1) by omega) with x|x
    · exact Nat.le_of_lt (u_strict x)
    · simp [x]
  have hs2 := Nat.mul_le_mul hlast hlast
  have v0 := values 0 (by omega)
  have vl := values (K-1) (by omega)
  rw [hf 0 (by omega)] at hs
  rw [hf (K-1) (by omega)] at hs2
  have hn := grow_index inc (K-1) (by omega)
  have hspan : 840*(n (K-1)-n 0)≤315*(K*K) := by
    have v : 105*(8*(n (K-1)-n 0))≤105*(3*K*K) :=
      Nat.mul_le_mul_left 105 (Nat.le_trans span (Nat.sub_le _ _))
    calc
      840*(n (K-1)-n 0)=105*(8*(n (K-1)-n 0)) := by omega
      _ ≤ 105*(3*K*K) := v
      _ = 315*(K*K) := by
        change 105*((3*K)*K)=(105*3)*(K*K)
        ac_rfl
  omega

end StrongRudin.Recorded1578
#print axioms StrongRudin.Recorded1578.q840_phase_quadratic
#print axioms StrongRudin.Recorded1578.q840_no_anchor_quadratic
