import StrongRudin.DyadicBaseCompletion

namespace StrongRudin.Numeric
open WithZero
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- An actual unit in ℚ₂ reduces to one; this is proved against the
literal Mathlib reduction map. -/
theorem dyadicUnit_sub_one_norm_le {u : ℚ_[2]} (hu : ‖u‖=1) :
    ‖u-1‖ ≤ (1/2:ℝ) := by
  let z : ℤ_[2] := ⟨u,hu.le⟩
  have hz : IsUnit z := PadicInt.isUnit_iff.mpr hu
  let f := PadicInt.toZModPow (p:=2) 1
  have hf : f z = 1 := by
    have H : IsUnit (f z) := hz.map f
    change IsUnit (show ZMod 2 from f z) at H
    change (show ZMod 2 from f z) = 1
    have ne : (show ZMod 2 from f z) ≠ 0 := H.ne_zero
    have E (x : ZMod 2) : x=0 ∨ x=1 := by
      have H := ZMod.val_lt x
      have V : x.val = 0 ∨ x.val = 1 := by omega
      rcases V with h|h
      · exact Or.inl (by simpa only [h,Nat.cast_zero] using (ZMod.natCast_zmod_val x).symm)
      · exact Or.inr (by simpa only [h,Nat.cast_one] using (ZMod.natCast_zmod_val x).symm)
    exact (E (f z)).resolve_left ne
  have hk : z-1 ∈ RingHom.ker f := by
    rw [RingHom.mem_ker,map_sub,hf,map_one,sub_self]
  change z-1 ∈ RingHom.ker (PadicInt.toZModPow (p:=2) 1) at hk
  rw [PadicInt.ker_toZModPow,pow_one,Ideal.mem_span_singleton] at hk
  obtain ⟨a,ha⟩ := hk
  have E : u-1 = (2:ℚ_[2])*(a:ℚ_[2]) := congrArg (fun t : ℤ_[2] => (t:ℚ_[2])) ha
  have n2 : ‖(2:ℚ_[2])‖ = (2:ℝ)⁻¹ := Padic.norm_p
  rw [E,norm_mul,n2]
  exact (mul_le_mul_of_nonneg_left (PadicInt.norm_le_one a) (by positivity)).trans_eq (by norm_num)

/-- The two polynomials used for the actual dyadic base have literal
unit/nonunit behavior: ζ₈−1 is an actual uniformizer and 2α−1 is a unit. -/
theorem dyadic_base_generator_values
    {L : Type*} [Field L] [CharZero L]
    (W : Valuation L ℤᵐ⁰) (h2 : W (2:L)=exp (-4:ℤ))
    {z a : L} (hz : z^4 = -1) (ha : a^2-a-1=0) :
    W z=1 ∧ W (z-1)=exp (-1:ℤ) ∧ W a=1 ∧ W (2*a-1)=1 := by
  have h2lt : W (2:L) < 1 := by
    rw [h2,← exp_zero]; exact exp_lt_exp.mpr (by decide)
  have hzval : W z=1 := by
    have H : (W z)^4=1 := by rw [← map_pow,hz,W.map_neg,map_one]
    exact ((pow_left_inj₀ zero_le zero_le (by decide : (4:ℕ) ≠ 0)).mp) (H.trans (one_pow _).symm)
  let x := z-1
  have hxle : W x≤1 := by
    simp only [x,sub_eq_add_neg]
    exact W.map_add_le hzval.le (by rw [W.map_neg,map_one])
  have hpol : x^4=-(2*(2*x^3+3*x^2+2*x+1)) := by dsimp [x]; linear_combination hz
  have hl : W (2*x^3+3*x^2+2*x+1)≤1 := by
    have h3 : W (3:L)≤1 := by
      rw [show (3:L)=2+1 by norm_num]
      apply W.map_add_le h2lt.le
      simp
    have hx3 : W (x^3)≤1 := by rw [map_pow]; exact pow_le_one₀ zero_le hxle
    have hx2 : W (x^2)≤1 := by rw [map_pow]; exact pow_le_one₀ zero_le hxle
    have m {c y:L} (hc : W c≤1) (hy : W y≤1) : W (c*y)≤1 := by
      rw [map_mul]; exact mul_le_one₀ hc zero_le hy
    exact W.map_add_le (W.map_add_le
      (W.map_add_le (m h2lt.le hx3) (m h3 hx2)) (m h2lt.le hxle)) (by simp)
  have hxs : W x < 1 := by
    by_contra! h
    have M : 1 ≤ W (x^4) := by rw [map_pow]; exact one_le_pow₀ h
    rw [hpol,W.map_neg,map_mul] at M
    have E := mul_le_mul_of_nonneg_left hl (zero_le : 0 ≤ W (2:L))
    rw [mul_one] at E
    exact (not_le_of_gt h2lt) (M.trans E)
  have hu : W (2*x^3+3*x^2+2*x+1)=1 := by
    have h3 : W (3:L)≤1 := by
      rw [show (3:L)=2+1 by norm_num]
      exact W.map_add_le h2lt.le (by simp)
    have hx3 : W (x^3)<1 := by rw [map_pow]; exact pow_lt_one₀ zero_le hxs (by decide)
    have hx2 : W (x^2)<1 := by rw [map_pow]; exact pow_lt_one₀ zero_le hxs (by decide)
    have m {c y:L} (hc : W c≤1) (hy : W y<1) : W (c*y)<1 := by
      rw [map_mul]
      exact (mul_le_mul_of_nonneg_right hc zero_le).trans_lt (by simpa using hy)
    have H := W.map_add_lt
      (W.map_add_lt (m h2lt.le hx3) (m h3 hx2)) (m h2lt.le hxs)
    simpa only [map_one] using W.map_add_eq_of_lt_right (y:=(1:L)) (by simpa only [map_one] using H)
  have hxval : W x=exp (-1:ℤ) := by
    have H := congrArg W hpol
    rw [map_pow,W.map_neg,map_mul,hu,mul_one,h2] at H
    apply (pow_left_inj₀ zero_le zero_le (by decide : (4:ℕ) ≠ 0)).mp
    rw [H,← exp_nsmul,Int.nsmul_eq_mul]
    norm_num
  have haEq : a^2=a+1 := by linear_combination ha
  have haval : W a=1 := by
    rcases lt_trichotomy (W a) 1 with lt|eq|gt
    · have H : W (a^2)=1 := by rw [haEq]; simpa using W.map_add_eq_of_lt_right (y:=(1:L)) (by simpa using lt)
      rw [map_pow] at H
      have T := pow_lt_one₀ zero_le lt (by decide : (2:ℕ) ≠ 0)
      exact (lt_irrefl _ (H ▸ T)).elim
    · exact eq
    · have H : (W a)^2 = W a := by
        rw [← map_pow,haEq,W.map_add_eq_of_lt_left (by simpa using gt)]
      rw [pow_two] at H
      exact mul_left_cancel₀ (ne_of_gt (zero_lt_one.trans gt)) (H.trans (mul_one _).symm)
  have H : W (2*a)<W (1:L) := by rw [map_mul,haval,mul_one,map_one]; exact h2lt
  exact ⟨hzval,hxval,haval,by simpa only [map_one] using W.map_sub_eq_of_lt_right H⟩

end
end StrongRudin.Numeric

#print axioms StrongRudin.Numeric.dyadicUnit_sub_one_norm_le
#print axioms StrongRudin.Numeric.dyadic_base_generator_values
