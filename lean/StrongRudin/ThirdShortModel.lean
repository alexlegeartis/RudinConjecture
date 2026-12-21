import StrongRudin.ThirdTailSpan
import StrongRudin.ThreeAgree
import StrongRudin.ThreeSignDivisors
import StrongRudin.SmallStepThirdIngress
import StrongRudin.Fermat0123Descent
import StrongRudin.QuartetThirdSlope

namespace StrongRudin.ThirdShortModel
open ThirdTailSpan
open SmallStepColumns

/-- The natural-coordinate information needed from the actual minimal
counterexample. `prior` is the nonterminal prior-benchmark inequality;
`same_half` records a per-column half-gap congruence. -/
structure Data (K : Nat) where
  Q : Nat
  a : Nat
  n : Nat→Nat
  x : Nat→Nat
  w : List Nat
  s : Nat→Nat→Bool
  positive : 0<Q
  evenQ : 2∣Q
  different : 4*Q≠24
  primitive : Nat.Coprime a (4*Q)
  inc : ∀ i, i+1<K → n i<n (i+1)
  hit : ∀ i, i<K → (x i)^2=a+(4*Q)*n i
  upper : ∀ i, i<K → n i≤I (K-1)
  prior : ∀ i, 4≤i → i+1<K → I i≤n i
  quadratic : 8*(n (K-1)-n 0) ≤ 3*K*K-2*K
  weights : ∀ p∈w, 2≤p
  pairwise : List.Pairwise Nat.Coprime w
  decreasing : List.Pairwise (fun p q : Nat => q<p) w
  total : w.prod=Q
  same_half : ∀ p∈w, ∀ i j, i<j → j<K → s p i=s p j →
    p∣(x j-x i)/2

namespace Data
variable {K : Nat} (D : Data K)

private theorem n_mono {i j : Nat} (ij : i≤j) (jK : j<K) : D.n i≤D.n j := by
  induction j with
  | zero =>
    have eq : i=0 := by omega
    rw [eq]
    exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i=j+1
    · rw [eq]
      exact Nat.le_refl _
    · have prior := ih (by omega) (by omega)
      exact Nat.le_trans prior (Nat.le_of_lt (D.inc j jK))

private theorem x_strict {i j : Nat} (ij : i<j) (jK : j<K) : D.x i<D.x j := by
  have nm := D.n_mono (show i≤j-1 by omega) (show j-1<K by omega)
  have y := D.inc (j-1) (by omega)
  rw [show j-1+1=j by omega] at y
  have nlt := Nat.lt_of_le_of_lt nm y
  by_cases h : D.x i<D.x j
  · exact h
  · have sq := Nat.pow_le_pow_left (show D.x j≤D.x i by omega) 2
    rw [D.hit j jK,D.hit i (by omega)] at sq
    have hs := Nat.mul_lt_mul_of_pos_left nlt (show 0<4*D.Q by have := D.positive; omega)
    omega

private theorem n_index {i : Nat} (hi : i<K) : i≤D.n i := by
  induction i with
  | zero => omega
  | succ i ih =>
    have lo := ih (by omega)
    have step := D.inc i hi
    omega

private theorem same_parity {i j : Nat} (hi : i<K) (hj : j<K) : D.x i%2=D.x j%2 := by
  have hitMod (r : Nat) (hr : r<K) : (D.x r%2)*(D.x r%2)%2=D.a%2 := by
    rw [← Nat.mul_mod,←Nat.pow_two,D.hit r hr]
    simp [Nat.add_mod,Nat.mul_mod]
  have e := hitMod i hi
  have f := hitMod j hj
  have hh : ∀ u v : Fin 2, u.val*u.val%2=v.val*v.val%2 → u.val=v.val := by decide
  exact hh ⟨_,Nat.mod_lt _ (by decide)⟩ ⟨_,Nat.mod_lt _ (by decide)⟩ (e.trans f.symm)

private theorem two_half {i j : Nat} (ij : i<j) (hj : j<K) :
    D.x j-D.x i=2*((D.x j-D.x i)/2) := by
  have le := Nat.le_of_lt (D.x_strict ij hj)
  have mod := Nat.mod_add_div (D.x j-D.x i) 2
  have even := D.same_parity (by omega : i<K) hj
  omega

private theorem early_lower (h9 : 9≤K) (h12 : K≤12) :
    earlyLower K≤D.n (K-9) := by
  by_cases eq : K=12
  · subst K
    change 4 ≤ D.n 3
    by_cases good : 4 ≤ D.n 3
    · exact good
    · exfalso
      have e0 := D.inc 0 (by decide)
      have e1 := D.inc 1 (by decide)
      have e2 := D.inc 2 (by decide)
      change D.n 0 < D.n 1 at e0
      change D.n 1 < D.n 2 at e1
      change D.n 2 < D.n 3 at e2
      have n0 : D.n 0=0 := by omega
      have n1 : D.n 1=1 := by omega
      have n2 : D.n 2=2 := by omega
      have n3 : D.n 3=3 := by omega
      have h0 := D.hit 0 (by decide)
      have h1 := D.hit 1 (by decide)
      have h2 := D.hit 2 (by decide)
      have h3 := D.hit 3 (by decide)
      rw [n0,Nat.mul_zero,Nat.add_zero] at h0
      rw [n1,Nat.mul_one] at h1
      rw [n2,Nat.mul_comm (4*D.Q) 2] at h2
      rw [n3,Nat.mul_comm (4*D.Q) 3] at h3
      exact StrongRudin.Quartet.Fermat0123.no_nat_ap _ _ _ _ _ _
        (have := D.positive; by omega) h0 h1 h2 h3
  · rw [earlyLower,if_neg eq]
    exact D.n_index (by omega)

private theorem window_ratio {B count L M C : Nat}
    (BK : B≤K) (many : 2^count*2<B)
    (lower : L≤D.n (K-B)) (geom : (I (K-1)-L-M)^2≤4*M*L)
    (constant : M=25∧C=977 ∨ M=27∧C=1231 ∨ M=98∧C=60000) :
    (D.w.take count).prod^4 < C*D.Q := by
  let xs := List.range' (K-B) B
  let p := D.w.take count
  let t := D.w.drop count
  have pt : p++t=D.w := List.take_append_drop _ _
  have pop : 2^p.length*2 < xs.length := by
    have le : p.length≤count := by simp only [p,List.length_take]; omega
    have power := Nat.pow_le_pow_right (by decide : 0<(2:Nat)) le
    have mul := Nat.mul_le_mul_right 2 power
    exact Nat.lt_of_le_of_lt mul (by simpa [xs] using many)
  obtain ⟨i,hi,j,hj,k,hk,ij,jk,agree⟩ :=
    ThreeAgree.three_aligned D.s p xs (List.pairwise_lt_range' 1 (by decide)) pop
  have ib : K-B≤i ∧ i<K := by
    have e := List.mem_range'_1.mp hi
    change K-B≤i ∧ i<(K-B)+B at e
    omega
  have kb : k<K := by
    have e := List.mem_range'_1.mp hk
    change K-B≤k ∧ k<(K-B)+B at e
    omega
  let U := (D.x j-D.x i)/2
  let V := (D.x k-D.x j)/2
  have e1 : D.x j-D.x i=2*U := D.two_half ij (by omega)
  have e2 : D.x k-D.x j=2*V := D.two_half jk kb
  have e3 : D.x k-D.x i=2*(U+V) := by
    have a := D.x_strict ij (by omega)
    have b := D.x_strict jk kb
    omega
  have signed : (8*(D.Q:Int)*(p.prod:Int)^2) ∣
      (2*(U:Int))*(2*(V:Int))*(2*(U:Int)+2*(V:Int)) := by
    have P : (p++t).prod=D.Q := by rw [pt,D.total]
    rw [← P]
    apply ThreeSignDivisors.full_gaps (pre:=p) (rest:=t)
      (pt.symm ▸ D.pairwise) (fun c=>D.s c i) (fun c=>D.s c j) (fun c=>D.s c k) agree
    · intro c hc H; exact D.same_half c (pt ▸ hc) _ _ ij (by omega) H
    · intro c hc H; exact D.same_half c (pt ▸ hc) _ _ jk kb H
    · intro c hc H
      have dv := D.same_half c (pt ▸ hc) _ _ (by omega : i<k) kb H
      rw [e3] at dv
      simpa using dv
  have up : 0<(2:Int)*U := by
    have h := D.x_strict ij (by omega)
    omega
  have vp : 0<(2:Int)*V := by have h := D.x_strict jk kb; omega
  have Llow : L≤D.n i := Nat.le_trans lower (D.n_mono ib.1 ib.2)
  have spanNat := span_of_indices (show 0<4*D.Q by have := D.positive; omega)
    (Nat.le_of_lt (D.x_strict (by omega : i<k) kb)) Llow (D.upper k kb)
    (D.hit i ib.2) (D.hit k kb) geom
  rw [e3] at spanNat
  have spanInt : (2*(U:Int)+2*(V:Int))^2≤4*(D.Q:Int)*M := by
    have h : ((2*(U+V))^2 : Nat)≤4*D.Q*M := spanNat
    have e := Int.ofNat_le.mpr h
    simp only [Int.natCast_pow,Int.natCast_add,Int.natCast_mul] at e
    rw [show (2:Int)*U+2*V=2*((U:Int)+V) by grind]
    exact e
  have Qp : 0<(D.Q:Int) := by have := D.positive; omega
  have conclusion : ((p.prod:Int)^4) < (C:Int)*D.Q := by
    rcases constant with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact TripleRootBound.bound_span25 Qp up vp signed (by omega)
    · exact TripleRootBound.bound_span27 Qp up vp signed (by omega)
    · exact TripleRootBound.bound_span98 Qp up vp signed (by omega)
  apply Int.ofNat_lt.mp
  simpa only [Int.natCast_pow,Int.natCast_mul] using conclusion

private theorem impossible_tiny (h9 : 9≤K) (tiny : D.Q≤39) : False :=
  SmallStepPeriods.excludes_small_step
    (by have := D.positive; omega : 0<4*D.Q) (by omega) (by
      obtain ⟨r,e⟩ := D.evenQ
      refine ⟨r,?_⟩
      rw [e,←Nat.mul_assoc])
    D.different D.primitive h9 D.x D.n (fun i hi=>D.x_strict (by omega) hi)
    D.hit D.quadratic

/-- Exact lower bounds on the progression step in the three domains
where the uniform third-multiple cutoff is needed. -/
theorem exceeds_third_bound (h9 : 9≤K) (h248 : K≤248) :
    (K≤12 → 8*51^3 < 4*D.Q) ∧
    (13≤K → K≤21 → 8*96^3 < 4*D.Q) ∧
    (22≤K → 8*2020^3 < 4*D.Q) := by
  refine ⟨?_,?_,?_⟩
  · intro h12
    by_cases Y : 8*51^3<4*D.Q
    · exact Y
    · have rat := D.window_ratio (B:=9) (count:=2) (M:=27) (C:=1231)
        h9 (by decide) (D.early_lower h9 h12)
        (early_tail_cert h9 h12) (by decide)
      have Qc := two_column_caps (by decide : (51=51 ∧ 1231=1231) ∨ _)
        D.w D.weights D.pairwise D.decreasing D.total rat (by omega)
      exact False.elim (D.impossible_tiny h9 (by omega))
  · intro h13 h21
    by_cases Y : 8*96^3<4*D.Q
    · exact Y
    · have rat := D.window_ratio (B:=9) (count:=2) (M:=25) (C:=977)
        h9 (by decide) (D.prior (K-9) (by omega) (by omega))
        (nine_tail_cert h13 h248) (by decide)
      have Qc := two_column_caps (show (96=51 ∧ 977=1231) ∨ (96=96 ∧ 977=977) by decide)
        D.w D.weights D.pairwise D.decreasing D.total rat (by omega)
      exact False.elim (D.impossible_tiny h9 (by omega))
  · intro h22
    by_cases Y : 8*2020^3<4*D.Q
    · exact Y
    · have rat := D.window_ratio (B:=17) (count:=3) (M:=98) (C:=60000)
        (by omega) (by decide) (D.prior (K-17) (by omega) (by omega))
        (seventeen_tail_cert h22 h248) (by decide)
      exact False.elim (D.impossible_tiny h9
        (three_column_cap D.w D.weights D.pairwise D.decreasing D.total rat (by omega)))

/-- The resulting normalized diameter bound for the three window cases.
It is not an assertion that a particular table already uses the rule. -/
def width (K : Nat) : Nat := if K≤12 then 51 else if K≤21 then 96 else 2020

theorem uniform_third_exclusion (h9 : 9≤K) (h248 : K≤248)
    {a e g : Int} {b c d : Nat} (hg : 0<g) (sign : e=1 ∨ e= -1)
    (shape : 0<b ∧ b<c ∧ c<d ∧ b+c≤d) (diam : d≤width K)
    (prim : Int.gcd a (4*(D.Q:Int))=1)
    (slope : a*((Quartet.ThirdSlope.third b c d).1-(b:Int)*c*(Quartet.ThirdSlope.third b c d).2) =
      ((b:Int)*c*d)*(Quartet.ThirdSlope.third b c d).2*(e*(4*(D.Q:Int))*g)) : False := by
  have Qp := D.positive
  have upper := Quartet.ThirdSlope.step_bound_of_homogeneous
    (by omega : 0<4*(D.Q:Int)) hg sign
    (show (0:Int)<b ∧ (b:Int)<c ∧ (c:Int)<d ∧ (b:Int)+c≤d from
      ⟨by omega,by omega,by omega,by omega⟩) prim slope
  have upperNat : 4*D.Q ≤ 8*d^3 := by exact_mod_cast upper
  have cube := Nat.pow_le_pow_left diam 3
  have cmp := Nat.le_trans upperNat (Nat.mul_le_mul_left 8 cube)
  obtain ⟨small,medium,large⟩ := D.exceeds_third_bound h9 h248
  unfold width at cmp
  by_cases A : K≤12
  · rw [if_pos A] at cmp
    exact (Nat.not_le_of_lt (small A)) cmp
  · rw [if_neg A] at cmp
    by_cases B : K≤21
    · rw [if_pos B] at cmp
      exact (Nat.not_le_of_lt (medium (by omega) B)) cmp
    · rw [if_neg B] at cmp
      exact (Nat.not_le_of_lt (large (by omega))) cmp

end Data
end StrongRudin.ThirdShortModel

#print axioms StrongRudin.ThirdShortModel.Data.exceeds_third_bound

#print axioms StrongRudin.ThirdShortModel.Data.uniform_third_exclusion
