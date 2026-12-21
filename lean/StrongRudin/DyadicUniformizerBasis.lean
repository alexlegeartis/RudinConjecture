import StrongRudin.DyadicUniformizerSpan

namespace StrongRudin.Numeric
open WithZero

/-- The first e uniformizer powers have mutually distinct coefficient
valuation classes. This works with a proper subgroup of the ambient raw
value group, using its generator d instead of pretending d=1. -/
theorem uniformizer_powers_independent
    {U T : Type*} [Field U] [Field T] [Algebra U T]
    (V : Valuation U ℤᵐ⁰) (W : Valuation T ℤᵐ⁰)
    (π : T) (d e : ℕ) (hd : 0 < d)
    (hπ : W π = exp (-(d:ℤ)))
    (hscale : ∀ a : U, W (algebraMap U T a) = (V a)^(d*e)) :
    LinearIndependent U (fun i : Fin e => π^i.val) := by
  classical
  apply Fintype.linearIndependent_iff.mpr
  intro c hs i
  by_contra hc
  let S : Finset (Fin e) := Finset.univ.filter (fun j => c j ≠ 0)
  let f (j : Fin e) := c j • π^j.val
  have hi : i ∈ S := by simp [S,hc]
  have sum0 : ∑ j ∈ S, f j = 0 := by
    unfold S
    rw [Finset.sum_filter]
    refine Eq.trans (Finset.sum_congr rfl ?_) hs
    intro j _
    by_cases h : c j = 0 <;> simp [f,h]
  have p0 : W π ≠ 0 := by simp [hπ]
  have dd : (0:ℤ)<d := by exact_mod_cast hd
  have ee : (0:ℤ)<e := by exact_mod_cast (i.isLt.trans_le' (Nat.zero_le i.val))
  have num0 (j : Fin e) (hj : j ∈ S) : V (c j) ≠ 0 :=
    (V.ne_zero_iff).mpr (Finset.mem_filter.mp hj).2
  have val0 (j : Fin e) (hj : j ∈ S) : W (f j) ≠ 0 := by
    simp only [f,Algebra.smul_def,map_mul,map_pow,hscale]
    exact mul_ne_zero (pow_ne_zero _ (num0 j hj)) (pow_ne_zero _ p0)
  have logs (j : Fin e) (hj : j ∈ S) :
      (W (f j)).log = ((e:ℤ)*(V (c j)).log - (j.val:ℤ))*(d:ℤ) := by
    simp only [f,Algebra.smul_def,map_mul,map_pow,hscale]
    rw [WithZero.log_mul (pow_ne_zero _ (num0 j hj)) (pow_ne_zero _ p0),
      WithZero.log_pow,WithZero.log_pow,hπ,WithZero.log_exp]
    simp only [Int.nsmul_eq_mul,Nat.cast_mul]
    ring
  have distinct_lt (j k : Fin e) (hj : j ∈ S) (hk : k ∈ S) (hlt : j.val < k.val) :
      W (f j) ≠ W (f k) := by
    intro h
    have H := congrArg WithZero.log h
    rw [logs j hj,logs k hk] at H
    have eq := mul_right_cancel₀ dd.ne' H
    have h0 : (j.val:ℤ) < k.val := by exact_mod_cast hlt
    have h1 : (k.val:ℤ) < e := by exact_mod_cast k.isLt
    have h2 : (0:ℤ) ≤ j.val := by positivity
    rcases le_or_gt (V (c k)).log (V (c j)).log with hle|hgt
    · have hm := mul_le_mul_of_nonneg_left hle ee.le
      omega
    · have hge : (V (c j)).log + 1 ≤ (V (c k)).log := by omega
      have hm := mul_le_mul_of_nonneg_left hge ee.le
      nlinarith only [hm,eq,h1,h2]
  obtain ⟨j,hj,hm⟩ := Finset.exists_max_image S (fun j => W (f j)) ⟨i,hi⟩
  have unique : ∀ k ∈ S \ {j}, W (f k) < W (f j) := by
    intro k hk
    have hkS := (Finset.mem_sdiff.mp hk).1
    refine lt_of_le_of_ne (hm k hkS) ?_
    rcases lt_or_gt_of_ne (show k.val ≠ j.val from fun h =>
      (Finset.mem_sdiff.mp hk).2 (Finset.mem_singleton.mpr (Fin.ext h))) with hlt|hlt
    · exact distinct_lt k j hkS hj hlt
    · exact (distinct_lt j k hj hkS hlt).symm
  have H := W.map_sum_eq_of_lt hj unique
  rw [sum0,map_zero] at H
  exact val0 j hj H.symm

/-- When the verified digit blocks are available, both the closed spanning
and valuation-class independence parts give a true power basis. This
does not posit `[T:U]=e` as an extra input. -/
noncomputable def uniformizer_basis_of_blocks
    {U T : Type*} [NontriviallyNormedField U] [CompleteSpace U]
    [Field T] [Valued T ℤᵐ⁰] [T2Space T] [Algebra U T] [ContinuousSMul U T]
    (V : Valuation U ℤᵐ⁰) (π : T) (d e : ℕ) (hd : 0 < d)
    (hπ : (Valued.v : Valuation T ℤᵐ⁰) π = exp (-(d:ℤ)))
    (hscale : ∀ a : U, (Valued.v : Valuation T ℤᵐ⁰) (algebraMap U T a) = (V a)^(d*e))
    (w : U) (hwl : (Valued.v : Valuation T ℤᵐ⁰) (algebraMap U T w) < 1)
    (hw₀ : (Valued.v : Valuation T ℤᵐ⁰) (algebraMap U T w) ≠ 0)
    (approx : ∀ (N : ℕ) (x : T), (Valued.v : Valuation T ℤᵐ⁰) x ≤ 1 →
      ∃ (c : Fin e → U) (r : T), (Valued.v : Valuation T ℤᵐ⁰) r ≤ 1 ∧
        x = (∑ i : Fin e, algebraMap U T (c i) * π^i.val) + (algebraMap U T w)^N*r) :
    Module.Basis (Fin e) U T :=
  Module.Basis.mk (uniformizer_powers_independent V Valued.v π d e hd hπ hscale)
    ((uniformizer_powers_span_of_blocks π e w hwl hw₀ approx).symm.le)

#print axioms StrongRudin.Numeric.uniformizer_powers_independent
#print axioms StrongRudin.Numeric.uniformizer_basis_of_blocks

end StrongRudin.Numeric
