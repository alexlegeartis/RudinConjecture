import StrongRudin.DyadicBaseBlocks
import StrongRudin.AdicIntegralSynthesis

namespace StrongRudin.Numeric
open StrongRudin.FixedPivot IsDedekindDomain WithZero IsLocalRing
open scoped NumberField
noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private abbrev ratTwo : HeightOneSpectrum ℤ :=
  (Rat.HeightOneSpectrum.primesEquiv (R:=ℤ)).symm ⟨2,Nat.prime_two⟩

private theorem ratTwo_ideal : ratTwo.asIdeal = dyadicPrime := by
  change (Ideal.span {(2:ℤ)}).map
    (Rat.IsIntegralClosure.intEquiv ℤ).symm.toRingHom = Ideal.span {(2:ℤ)}
  rw [Ideal.map_span,Set.image_singleton,map_ofNat]

variable {K : Type*} [Field K] [NumberField K]
variable (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver dyadicPrime]

/-- The actual integral scalar inclusion matches the already chosen
embedding of the two-adic rational field in the base completion. -/
def dyadicPadicIntEmbedding : ℤ_[2] →+* v.adicCompletionIntegers K := by
  let : v.asIdeal.LiesOver ratTwo.asIdeal := by rw [ratTwo_ideal]; infer_instance
  let f := PadicInt.adicCompletionIntegersEquiv ℤ ⟨2,Nat.prime_two⟩
  let f₀ : ℤ_[2] →+* ratTwo.adicCompletionIntegers ℚ :=
    { toFun := f, map_zero' := map_zero f, map_one' := map_one f
      map_add' := map_add f, map_mul' := map_mul f }
  exact (ActualCompletion.completedIntegerMap (K:=ℚ) (L:=K) ratTwo v).comp f₀

theorem dyadicPadicIntEmbedding_coe (a : ℤ_[2]) :
    (dyadicPadicIntEmbedding v a:v.adicCompletion K) = dyadicPadicEmbedding v a := by
  let : v.asIdeal.LiesOver ratTwo.asIdeal := by rw [ratTwo_ideal]; infer_instance
  change ActualCompletion.completedMap (K:=ℚ) (L:=K) ratTwo v
    ((PadicInt.adicCompletionIntegersEquiv ℤ ⟨2,Nat.prime_two⟩ a):ratTwo.adicCompletion ℚ) = _
  have E : ((PadicInt.adicCompletionIntegersEquiv ℤ (⟨2,Nat.prime_two⟩ : Nat.Primes)) a :
      ratTwo.adicCompletion ℚ) = Padic.adicCompletionEquiv ℤ ⟨2,Nat.prime_two⟩ a :=
    PadicInt.coe_adicCompletionIntegersEquiv_apply ℤ (⟨2,Nat.prime_two⟩ : Nat.Primes) a
  exact (congrArg (ActualCompletion.completedMap (K:=ℚ) (L:=K) ratTwo v) E).trans rfl

/-- A discrete valuation ring with raw order 4 for two is separated
for the two-adic ideal, irrespective of whether two is a uniformizer. -/
theorem dyadic_integers_two_separated {L : Type*} [Field L]
    (V : Valuation L ℤᵐ⁰) (h2 : V (2:L)=exp (-4:ℤ)) :
    IsHausdorff (Ideal.span {(2:V.valuationSubring)}) V.valuationSubring := by
  let O := V.valuationSubring
  refine ⟨?_⟩
  intro x hx
  apply Subtype.ext
  change (x:L)=0
  by_contra h
  have h0 : V (x:L) ≠ 0 := (V.ne_zero_iff).mpr h
  let n := (V (x:L)).log.natAbs+1
  have H := hx n
  rw [SModEq.zero,← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one,
    Ideal.span_singleton_pow] at H
  obtain ⟨u,hu⟩ := Ideal.mem_span_singleton.mp H
  have E : (x:L)=(2:L)^n*(u:L) := congrArg (fun x : O => (x:L)) hu
  have bound : V (x:L) ≤ (exp (-4:ℤ))^n := by
    rw [E,map_mul,map_pow,h2,mul_le_iff_le_one_right (pow_pos (zero_lt_iff.mpr (by simp : exp (-4:ℤ) ≠ 0)) _)]
    exact u.property
  have NN : exp (-4:ℤ)^n≠0 := by simp
  have G := (log_le_log h0 NN).mpr bound
  rw [log_pow,log_exp,Int.nsmul_eq_mul] at G
  have T : (V (x:L)).log ≥ -((V (x:L)).log.natAbs:ℤ) := by
    rw [Int.natCast_natAbs]; exact neg_abs_le _
  have N : (n:ℤ)=((V (x:L)).log.natAbs:ℤ)+1 := by simp [n]
  omega

/-- The full integral generation statement for the particular
dyadic base with residue α and uniformizer ζ₈−1. -/
theorem actual_dyadic_base_integral_powers
    (hf : v.asIdeal.inertiaDeg ℤ=2)
    (hbase : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) (2:v.adicCompletion K)=exp (-4:ℤ))
    {ζ α : v.adicCompletion K} (hz : ζ^4= -1) (ha : α^2-α-1=0)
    (x : v.adicCompletionIntegers K) :
    ∃ c : Fin 4 × Fin 2 → ℤ_[2],
      (x:v.adicCompletion K)=∑ ij, dyadicPadicEmbedding v (c ij) * (ζ-1)^ij.1.val * α^ij.2.val := by
  classical
  let L := v.adicCompletion K
  let O := v.adicCompletionIntegers K
  let V : Valuation L ℤᵐ⁰ := Valued.v
  let : CharZero L := (RingHom.charZero_iff (algebraMap K L).injective).mp inferInstance
  let first := dyadic_base_generator_values V hbase hz ha
  let pi : O := ⟨ζ-1,by change V (ζ-1)≤1; rw [first.2.1,← exp_zero,exp_le_exp]; decide⟩
  let a : O := ⟨α,first.2.2.1.le⟩
  let basis (ij : Fin 4 × Fin 2) : O := pi^ij.1.val*a^ij.2.val
  let f := dyadicPadicIntEmbedding v
  let : IsPrecomplete (Ideal.span {(2:ℤ_[2])}) ℤ_[2] := by
    have H : IsPrecomplete (maximalIdeal ℤ_[2]) ℤ_[2] := inferInstance
    exact (PadicInt.maximalIdeal_eq_span_p (p:=2)) ▸ H
  let : IsHausdorff (Ideal.span {f (2:ℤ_[2])}) O := by
    rw [map_ofNat]
    exact dyadic_integers_two_separated V hbase
  have step (t : O) : ∃ (c : Fin 4 × Fin 2 → ℤ_[2]) (r : O),
      t=(∑ ij, f (c ij)*basis ij)+f 2*r := by
    obtain ⟨i,j,r,h⟩ := dyadic_base_binary_block V α (ζ-1) first.2.1 hbase
      (actual_dyadic_four_digits v hf hbase ha) t
    let c (ij : Fin 4 × Fin 2) : ℤ_[2] := if ij.2=0 then (i ij.1).val else (j ij.1).val
    let r₀ : O := r
    refine ⟨c,r₀,?_⟩
    apply Subtype.ext
    change (t:L)=O.subtype ((∑ ij, f (c ij)*basis ij)+f 2*r₀)
    simp only [map_add,map_mul,map_sum,map_ofNat]
    rw [h,Fintype.sum_prod_type]
    congr 1
    apply Finset.sum_congr rfl
    intro k _
    rw [Fin.sum_univ_two]
    simp only [basis,c,ite_true,show (1:Fin 2)≠0 by decide,ite_false,Fin.val_zero,Fin.val_one,
      pow_zero,pow_one,mul_one,map_natCast,map_mul,map_pow,ValuationSubring.subtype_apply,pi,a]
    ring
  obtain ⟨c,h⟩ := StrongRudin.adic_integral_synthesis f (2:ℤ_[2]) basis step x
  refine ⟨c,?_⟩
  have H := congrArg O.subtype h
  simpa only [map_sum,map_mul,map_pow,basis,ValuationSubring.subtype_apply,pi,a,
    show ∀ z, (f z:L)=dyadicPadicEmbedding v z from dyadicPadicIntEmbedding_coe v,mul_assoc] using H

#print axioms StrongRudin.Numeric.dyadicPadicIntEmbedding_coe
#print axioms StrongRudin.Numeric.dyadic_integers_two_separated
#print axioms StrongRudin.Numeric.actual_dyadic_base_integral_powers

end
end StrongRudin.Numeric
