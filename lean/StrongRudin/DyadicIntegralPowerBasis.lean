import StrongRudin.DyadicUniformizerExponents

namespace StrongRudin.Numeric
open WithZero Polynomial IsLocalRing
open scoped IntermediateField
noncomputable section

/-- An actual uniformizer power expansion is integral precisely when all
its coefficients are integral. Nonzero terms have different normalized
value classes modulo the degree, so a nonintegral term cannot cancel. -/
theorem uniformizer_sum_integral_iff
    {U T : Type*} [Field U] [Field T] [Algebra U T]
    (V : Valuation U ℤᵐ⁰) (W : Valuation T ℤᵐ⁰) (π : T) (e : ℕ)
    (hπ : W π = exp (-1:ℤ))
    (hscale : ∀ a : U, W (algebraMap U T a) = (V a)^e)
    (c : Fin e → U) :
    W (∑ i : Fin e, algebraMap U T (c i) * π^i.val) ≤ 1 ↔
      ∀ i, V (c i) ≤ 1 := by
  let f (i : Fin e) := algebraMap U T (c i) * π^i.val
  have hπ₀ : W π ≠ 0 := by simp [hπ]
  have hπ_le : W π ≤ 1 := by
    rw [hπ,← exp_zero,exp_le_exp]
    decide
  have hz (i : Fin e) (hi : W (f i) ≠ 0) : V (c i) ≠ 0 := by
    intro h
    have hc := (V.zero_iff).mp h
    simp [f,hc] at hi
  have logs (i : Fin e) (hi : V (c i) ≠ 0) :
      (W (f i)).log = (e:ℤ)*(V (c i)).log-(i.val:ℤ) := by
    rw [show f i = _ by rfl,map_mul,map_pow,hscale,
      log_mul (pow_ne_zero _ hi) (pow_ne_zero _ hπ₀),log_pow,log_pow,hπ,log_exp]
    simp only [Int.nsmul_eq_mul,mul_neg,mul_one,sub_eq_add_neg]
  have distinct (i j : Fin e) (hi : W (f i) ≠ 0) (hj : W (f j) ≠ 0)
      (hij : i.val < j.val) : W (f i) ≠ W (f j) := by
    intro h
    have eq := congrArg WithZero.log h
    rw [logs i (hz i hi),logs j (hz j hj)] at eq
    have he : (0:ℤ)<e := by exact_mod_cast (Nat.zero_lt_of_lt i.isLt)
    have hij' : (i.val:ℤ)<j.val := by exact_mod_cast hij
    have hi' : (0:ℤ) ≤ (i.val:ℤ) := by positivity
    have hj' : (j.val:ℤ)<e := by exact_mod_cast j.isLt
    rcases le_or_gt (V (c j)).log (V (c i)).log with hle|hlt
    · have H := mul_le_mul_of_nonneg_left hle he.le
      omega
    · have H : (V (c i)).log+1 ≤ (V (c j)).log := by omega
      have H' := mul_le_mul_of_nonneg_left H he.le
      nlinarith only [H',eq,hi',hj']
  change W (∑ i : Fin e, f i) ≤ 1 ↔ _
  constructor
  · intro hsum i
    by_contra! hbad
    have c0 : V (c i) ≠ 0 := (zero_lt_one.trans hbad).ne'
    have f0 : W (f i) ≠ 0 := by
      simp only [f,map_mul,map_pow,hscale]
      exact mul_ne_zero (pow_ne_zero _ c0) (pow_ne_zero _ hπ₀)
    have logPos := (log_lt_log one_ne_zero c0).mpr hbad
    rw [log_one] at logPos
    have log1 : (1:ℤ) ≤ (V (c i)).log := by omega
    have why : 1 < W (f i) := by
      apply (log_lt_log one_ne_zero f0).mp
      rw [log_one,logs i c0]
      have hi : (i.val:ℤ)<e := by exact_mod_cast i.isLt
      have H := mul_le_mul_of_nonneg_left log1 (show (0:ℤ) ≤ e by positivity)
      omega
    obtain ⟨j,hj,hM⟩ :=
      Finset.exists_max_image Finset.univ (fun j => W (f j)) ⟨i,Finset.mem_univ i⟩
    have hiJ : 1 < W (f j) := why.trans_le (hM i (Finset.mem_univ i))
    have hJ0 : W (f j) ≠ 0 := (zero_lt_one.trans hiJ).ne'
    have hlt : ∀ k ∈ (Finset.univ : Finset (Fin e)) \ {j}, W (f k) < W (f j) := by
      intro k hk
      by_cases hk0 : W (f k) = 0
      · rw [hk0]
        exact zero_lt_one.trans hiJ
      have hjk : k.val ≠ j.val := fun h =>
        (Finset.mem_sdiff.mp hk).2 (Finset.mem_singleton.mpr (Fin.ext h))
      apply lt_of_le_of_ne (hM k (Finset.mem_univ k))
      rcases lt_or_gt_of_ne hjk with H|H
      · exact distinct k j hk0 hJ0 H
      · exact (distinct j k hJ0 hk0 H).symm
    rw [W.map_sum_eq_of_lt hj hlt] at hsum
    exact hsum.not_gt hiJ
  · intro hc
    apply W.map_sum_le
    intro i _
    change W (algebraMap U T (c i) * π ^ i.val) ≤ 1
    rw [map_mul,map_pow,hscale]
    exact mul_le_one₀ (pow_le_one₀ zero_le (hc i)) zero_le (pow_le_one₀ zero_le hπ_le)

/-- Restrict an existing field power basis to the rings of integers. The
statement gives the unique finite coefficient family over the actual O_U. -/
theorem integral_uniformizer_expansion
    {U T : Type*} [Field U] [Field T] [Algebra U T]
    (V : Valuation U ℤᵐ⁰) (W : Valuation T ℤᵐ⁰) (π : T) (e : ℕ)
    (hπ : W π = exp (-1:ℤ))
    (hscale : ∀ a : U, W (algebraMap U T a) = V a^e)
    (lin : LinearIndependent U (fun i : Fin e => π^i.val))
    (span : Submodule.span U (Set.range fun i : Fin e => π^i.val) = ⊤)
    (x : W.valuationSubring) :
    ∃! c : Fin e → V.valuationSubring,
      (x:T) = ∑ i, algebraMap U T (c i:U) * π^i.val := by
  classical
  let B := Module.Basis.mk lin span.symm.le
  let c (i : Fin e) : U := B.repr (x:T) i
  have hb : (⇑B : Fin e → T) = (fun i => π^i.val) := Module.Basis.coe_mk _ _
  have hs : (x:T) = ∑ i, algebraMap U T (c i) * π^i.val := by
    simpa only [Algebra.smul_def,hb,c] using (B.sum_repr (x:T)).symm
  have hsum : W (∑ i, algebraMap U T (c i) * π^i.val) ≤ 1 := hs ▸ x.property
  have hc := (uniformizer_sum_integral_iff V W π e hπ hscale c).mp hsum
  refine ⟨fun i => ⟨c i,hc i⟩,hs,?_⟩
  intro a ha
  have hy : (∑ i : Fin e, ((a i:U)-c i) • π^i.val : T) = 0 := by
    simp only [Algebra.smul_def,map_sub,sub_mul,Finset.sum_sub_distrib,← ha,← hs,sub_self]
  have hh := (Fintype.linearIndependent_iff.mp lin) _ hy
  funext i
  exact Subtype.ext (sub_eq_zero.mp (hh i))

#print axioms StrongRudin.Numeric.uniformizer_sum_integral_iff
#print axioms StrongRudin.Numeric.integral_uniformizer_expansion

end
end StrongRudin.Numeric
