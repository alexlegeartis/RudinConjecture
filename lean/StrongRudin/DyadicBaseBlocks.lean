import StrongRudin.DyadicBaseResidueDigits
import StrongRudin.DyadicActualUniformizer

namespace StrongRudin.Numeric
open WithZero
noncomputable section

/-- Four uniformizer digits leave a remainder divisible by two. Each
digit is one of the four residues in the basis 1, α. -/
theorem dyadic_base_binary_block {L : Type*} [Field L] [CharZero L]
    (V : Valuation L ℤᵐ⁰) (α π : L) (hπ : V π=exp (-1:ℤ)) (h2 : V (2:L)=exp (-4:ℤ))
    (digit : ∀ x : V.valuationSubring, ∃ (a b : Fin 2),
      V ((x:L)-((a.val:L)+b.val*α))<1) (x : V.valuationSubring) :
    ∃ (a b : Fin 4 → Fin 2) (r : V.valuationSubring),
      (x:L) = (∑ i : Fin 4, π^i.val*((a i).val+(b i).val*α)) + 2*(r:L) := by
  classical
  let O := V.valuationSubring
  have νπ : V π ≠ 0 := by rw [hπ]; simp
  have π0 : π ≠ 0 := (V.ne_zero_iff).mp νπ
  let aa (t : O) : Fin 2 := (digit t).choose
  let bb (t : O) : Fin 2 := (digit t).choose_spec.choose
  let u (t : O) : L := (aa t).val+(bb t).val*α
  have hu (t : O) : V ((t:L)-u t)<1 := (digit t).choose_spec.choose_spec
  have underUniformizer {y : L} (hy : V y<1) : V y≤V π := by
    by_cases hy0 : V y=0
    · rw [hy0]; exact zero_le
    · apply (log_le_log hy0 νπ).mp
      rw [hπ,log_exp]
      have H := (log_lt_log hy0 one_ne_zero).mpr hy
      rw [log_one] at H
      omega
  let tail (t : O) : O := ⟨((t:L)-u t)/π, by
    change V (((t:L)-u t)/π) ≤ 1
    rw [map_div₀,div_le_iff₀ (zero_lt_iff.mpr νπ),one_mul]
    exact underUniformizer (hu t)⟩
  have H (t : O) : (t:L)=u t+π*(tail t:L) := by
    change (t:L)=u t+π*(((t:L)-u t)/π)
    rw [← mul_div_assoc,mul_div_cancel_left₀ _ π0]
    ring
  let r : ℕ → O := fun n => tail^[n] x
  let S (n : ℕ) : L := ∑ i ∈ Finset.range n, π^i*u (r i)
  have expn (n : ℕ) : (x:L)=S n+π^n*(r n:L) := by
    induction n with
    | zero => simp [S,r]
    | succ n ih =>
      have sr : S (n+1)=S n+π^n*u (r n) := Finset.sum_range_succ ..
      have T : r (n+1)=tail (r n) := Function.iterate_succ_apply' ..
      rw [sr,T,pow_succ,ih,H (r n)]
      ring
  have q : V (π^4/(2:L))=1 := by
    rw [map_div₀,map_pow,hπ,h2,exponent_pow_neg_one]
    simp
  let t : O := ⟨(π^4/2)*(r 4:L),by
    change V ((π^4/2)*(r 4:L)) ≤ 1
    rw [map_mul,q,one_mul]
    exact (r 4).property⟩
  refine ⟨fun i => aa (r i.val),fun i => bb (r i.val),t,?_⟩
  have G : 2*(t:L)=π^4*(r 4:L) := by
    change (2:L)*(π^4/2*(r 4:L))=_
    rw [← mul_assoc, mul_comm (2:L),div_mul_cancel₀ _ (by norm_num)]
  rw [G,expn 4,Finset.sum_fin_eq_sum_range]
  rfl

end
end StrongRudin.Numeric

#print axioms StrongRudin.Numeric.dyadic_base_binary_block
