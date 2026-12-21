import StrongRudin.SmallStepResidueBound

namespace StrongRudin.SmallStepPeriods

theorem window_gap {q b k i : Nat} (hq : 0<q) (top : q≤156)
    (eight : 8∣q) (ne : q≠24) (bq : b<q) (prim : Nat.Coprime b q)
    (hk : 9≤k) (hi : i<(residues q b).length) :
    q*(3*k*k-2*k) < 8*((enumerate q (residues q b) (i+(k-1)))^2-
      (enumerate q (residues q b) i)^2) := by
  obtain ⟨v,rfl⟩ := eight
  let q := 8*v
  let l := residues q b
  let c := l.length
  let r := (k-1)%c
  let j := (k-1)/c
  have vp : 0<v := by omega
  let w : Fin 19 := ⟨v-1,by omega⟩
  have wq : 8*(w.val+1)=q := by dsimp [w,q]; omega
  have wo : w.val≠2 := by dsimp [w]; omega
  have checks := checked_small_phases w wo
  rw [wq] at checks
  have table := checks ⟨b,bq⟩ prim
  change 3*c^2≤8*q ∧ _ at table
  have hc : 0<c := Nat.zero_lt_of_lt (show i<c from hi)
  have rlt : r<c := Nat.mod_lt _ hc
  have kc : k=1+r+c*j := by have e := Nat.mod_add_div (k-1) c; dsimp [r,j]; omega
  have jlow : baseJ c r≤j := baseJ_le hc (by omega)
  obtain ⟨ini,step⟩ := table.2 ⟨i,hi⟩ ⟨r,rlt⟩
  let x := enumerate q l i
  let y := enumerate q l (i+r)
  have T : 0<gapPolynomial q c r x y j :=
    positive_gap (Int.natCast_nonneg _) (by exact_mod_cast table.1) (Int.ofNat_le.mpr jlow) ini step
  have sh : enumerate q l (i+(k-1))=q*j+y := by
    rw [show i+(k-1)= (i+r)+ l.length*j by dsimp [c] at kc; omega,
      enumerate_shift hc]
  have le' : x≤q*j+y := by
    rw [← sh]
    exact Nat.le_of_lt (enumerate_strict hc (by omega))
  have sq : x^2≤(q*j+y)^2 := Nat.pow_le_pow_left le' 2
  have kn : 2*k≤3*k*k := by
    have m := Nat.mul_le_mul_right k (show 2≤3*k by omega)
    simpa only [Nat.mul_assoc] using m
  change q*(3*k*k-2*k) < 8*((enumerate q l (i+(k-1)))^2-x^2)
  rw [sh]
  apply Int.ofNat_lt.mp
  simp only [Int.natCast_mul, Int.natCast_sub kn, Int.natCast_sub sq,
    Int.natCast_add, Int.natCast_pow]
  unfold gapPolynomial at T
  have e : (k:Int) = 1+(r:Int)+(c:Int)*(j:Int) := by
    exact_mod_cast kc
  change (q:Int)*(3*(k:Int)*(k:Int)-2*(k:Int)) < 8*(((q:Int)*j+y)^2-(x:Int)^2)
  rw [show (3:Int)*k*k=3*(k:Int)^2 by grind,e,
    show ((q:Int)*j+y) = y+q*j by omega]
  omega

/-- All positive primitive steps up to 156 other than the record
step 24 are impossible at the short benchmark whenever k≥9. -/
theorem excludes_small_step {q a k : Nat} (hq : 0<q) (top : q≤156)
    (eight : 8∣q) (ne : q≠24) (prim : Nat.Coprime a q) (hk : 9≤k)
    (x n : Nat → Nat) (inc : ∀ i, i+1<k → x i<x (i+1))
    (hit : ∀ i, i<k → (x i)^2 = a+q*n i)
    (short : 8*(n (k-1)-n 0)≤3*k*k-2*k) : False := by
  have residues_eq : ∀ i, i<k → (x i)^2%q=a%q := by intro i hi; rw [hit i hi]; simp
  have cop : Nat.Coprime (a%q) q := by
    change Nat.gcd (a%q) q=1
    change Nat.gcd a q=1 at prim
    rwa [← Nat.gcd_rec q a,Nat.gcd_comm]
  obtain ⟨i,hi,span⟩ := gap_from_period hq (by omega : 0<k) x inc residues_eq
  have lower := window_gap hq top eight ne (Nat.mod_lt _ hq) cop hk hi
  have scale := Nat.mul_le_mul_left 8 span
  have eq : x (k-1)^2-x 0^2=q*(n (k-1)-n 0) := by
    rw [hit (k-1) (by omega),hit 0 (by omega),Nat.add_sub_add_left,←Nat.mul_sub_left_distrib]
  rw [eq,show 8*(q*(n (k-1)-n 0))=q*(8*(n (k-1)-n 0)) by ac_rfl] at scale
  have cap := Nat.mul_le_mul_left q short
  omega

end StrongRudin.SmallStepPeriods

#print axioms StrongRudin.SmallStepPeriods.excludes_small_step
