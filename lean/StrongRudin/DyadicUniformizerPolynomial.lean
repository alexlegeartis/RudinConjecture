import StrongRudin.DyadicActualRatioTower
import Mathlib.Algebra.Polynomial.AlgebraMap

namespace StrongRudin.Numeric
open WithZero Polynomial
noncomputable section

/-- The monic degree-e relation of a uniformizer in the totally ramified piece
has the Eisenstein valuations, also in an ambient value group scaled by d.
The equal-largest-term argument is about the polynomial itself, not its derivative. -/
theorem uniformizer_relation_eisenstein_values
    {U T : Type*} [Field U] [Field T] [Algebra U T]
    (V : Valuation U ℤᵐ⁰) (W : Valuation T ℤᵐ⁰)
    (P : U[X]) (hm : P.Monic) (he : 0 < P.natDegree)
    (d : ℕ) (hd : 0 < d) (π : T) (hπ : W π = exp (-(d:ℤ)))
    (hscale : ∀ a : U, W (algebraMap U T a) = (V a)^(d*P.natDegree))
    (hroot : aeval π P = 0) :
    V (P.coeff 0) = exp (-1:ℤ) ∧ ∀ n < P.natDegree, V (P.coeff n) < 1 := by
  classical
  let e := P.natDegree
  let S := Finset.range (e+1)
  let f (i : ℕ) := algebraMap U T (P.coeff i) * π^i
  have dp : (0:ℤ) < d := by exact_mod_cast hd
  have ep : (0:ℤ) < e := by exact_mod_cast he
  have pi0 : W π ≠ 0 := by simp [hπ]
  have cnz (i : ℕ) (hi : W (f i) ≠ 0) : V (P.coeff i) ≠ 0 := by
    intro hz
    apply hi
    have hp : d*P.natDegree ≠ 0 := mul_ne_zero hd.ne' he.ne'
    simp only [f,map_mul,map_pow,hscale,hz,zero_pow hp,zero_mul]
  have hlog (i : ℕ) (hi : W (f i) ≠ 0) :
      (W (f i)).log = ((e:ℤ)*(V (P.coeff i)).log-(i:ℤ))*(d:ℤ) := by
    unfold f
    rw [map_mul,map_pow,hscale,WithZero.log_mul (pow_ne_zero _ (cnz i hi)) (pow_ne_zero _ pi0),
      WithZero.log_pow,WithZero.log_pow,hπ,WithZero.log_exp]
    simp only [Int.nsmul_eq_mul,Nat.cast_mul]
    ring
  have dis (i j : ℕ) (hij : i < j) (hdif : j-i < e)
      (hi : W (f i) ≠ 0) (hj : W (f j) ≠ 0) : W (f i) ≠ W (f j) := by
    intro h
    have hl := congrArg WithZero.log h
    rw [hlog i hi,hlog j hj] at hl
    have eq := mul_right_cancel₀ dp.ne' hl
    have h' : (j:ℤ) - i < e := by omega
    have hij' : (i:ℤ) < j := by exact_mod_cast hij
    rcases le_or_gt (V (P.coeff j)).log (V (P.coeff i)).log with hle|hlt
    · have hh := mul_le_mul_of_nonneg_left hle ep.le
      omega
    · have hle : (V (P.coeff i)).log+1 ≤ (V (P.coeff j)).log := by omega
      have hh := mul_le_mul_of_nonneg_left hle ep.le
      nlinarith only [hh,eq,h']
  have heS : e ∈ S := by simp [S]
  have inc (i : ℕ) (h : i ∈ S) : i ≤ e :=
    Nat.le_of_lt_succ (Finset.mem_range.mp h)
  have htop : W (f e) = (W π)^e := by
    change W (algebraMap U T (P.coeff P.natDegree)*π^e) = _
    rw [show P.coeff P.natDegree = 1 from hm,map_one,one_mul,map_pow]
  have htop0 : W (f e) ≠ 0 := htop.trans_ne (pow_ne_zero _ pi0)
  have hs : ∑ i ∈ S, f i = 0 := by
    simpa only [aeval_eq_sum_range,Algebra.smul_def] using hroot
  obtain ⟨j,hj,hmax⟩ := Finset.exists_max_image S (fun i => W (f i)) ⟨e,heS⟩
  have hj0 : W (f j) ≠ 0 := by
    intro h
    exact htop0 (le_antisymm (h ▸ hmax e heS) zero_le)
  have htie : ∃ k ∈ S \ {j}, W (f k) = W (f j) := by
    by_contra! h
    have hx : ∀ i ∈ S \ {j}, W (f i) < W (f j) := by
      intro i hi
      exact lt_of_le_of_ne (hmax i (Finset.mem_sdiff.mp hi).1) (h i hi)
    have H := W.map_sum_eq_of_lt hj hx
    rw [hs,map_zero] at H
    exact hj0 H.symm
  obtain ⟨k,hk,htie⟩ := htie
  have hkS : k ∈ S := (Finset.mem_sdiff.mp hk).1
  have hk0 : W (f k) ≠ 0 := htie.trans_ne hj0
  have hkj : k ≠ j := by simpa using (Finset.mem_sdiff.mp hk).2
  have endpoints (i j : ℕ) (hi : i ∈ S) (hj : j ∈ S) (hij : i < j)
      (hi' : W (f i) ≠ 0) (hj' : W (f j) ≠ 0) (ht : W (f i) = W (f j)) :
      i = 0 ∧ j = e := by
    have h1 := inc i hi
    have h2 := inc j hj
    by_cases bad : j-i < e
    · exact (dis i j hij bad hi' hj' ht).elim
    · omega
  have hx : W (f 0) = W (f e) ∧ W (f e) = W (f j) := by
    rcases lt_or_gt_of_ne hkj with hlt|hgt
    · obtain ⟨rfl,rfl⟩ := endpoints k j hkS hj hlt hk0 hj0 htie
      exact ⟨htie,rfl⟩
    · obtain ⟨rfl,rfl⟩ := endpoints j k hj hkS hgt hj0 hk0 htie.symm
      exact ⟨htie.symm,htie⟩
  have heLog : (W (f e)).log = -(e:ℤ)*(d:ℤ) := by
    rw [hlog e htop0,show P.coeff e = 1 from hm,map_one,WithZero.log_one,mul_zero,zero_sub]
  have h0 : V (P.coeff 0) = exp (-1:ℤ) := by
    have n := hx.1.trans_ne htop0
    have H := congrArg WithZero.log hx.1
    rw [hlog 0 n,heLog,Nat.cast_zero,sub_zero] at H
    have H' := mul_right_cancel₀ dp.ne' H
    have h := mul_left_cancel₀ ep.ne'
      (show (e:ℤ)*(V (P.coeff 0)).log = (e:ℤ)*(-1) by linarith only [H'])
    exact (exp_log (cnz 0 n)).symm.trans (congrArg exp h)
  refine ⟨h0,?_⟩
  intro i hi
  by_cases i0 : i = 0
  · rw [i0,h0,← exp_zero,exp_lt_exp]
    decide
  by_cases hc : P.coeff i = 0
  · simp [hc]
  have hn : W (f i) ≠ 0 := by
    simp only [f,map_mul,map_pow,hscale]
    exact mul_ne_zero (pow_ne_zero _ ((V.ne_zero_iff).mpr hc)) (pow_ne_zero _ pi0)
  have hwe : W (f i) < W (f e) := by
    have hiS : i ∈ S := Finset.mem_range.mpr (by omega)
    refine lt_of_le_of_ne ((hmax _ hiS).trans hx.2.symm.le) ?_
    exact dis _ _ hi (by omega) hn htop0
  have H := (WithZero.log_lt_log hn htop0).mpr hwe
  rw [hlog i hn,heLog] at H
  have H' : (e:ℤ)*(V (P.coeff i)).log - (i:ℤ) < -(e:ℤ) := by
    by_contra! G
    exact H.not_ge (mul_le_mul_of_nonneg_right G dp.le)
  apply (WithZero.log_lt_log ((V.ne_zero_iff).mpr hc) one_ne_zero).mp
  rw [WithZero.log_one]
  by_contra! hC
  have h' := mul_nonneg ep.le hC
  have hi' : (i:ℤ)<e := by exact_mod_cast hi
  omega

#print axioms StrongRudin.Numeric.uniformizer_relation_eisenstein_values

end
end StrongRudin.Numeric
