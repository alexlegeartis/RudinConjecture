import StrongRudin.FixedPivotFontaineSource
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.RingTheory.AdicCompletion.Basic

namespace StrongRudin.FixedPivot.FontaineSource
open Filter MonoidWithZeroHom.ValueGroup₀
open scoped Topology NNReal
noncomputable section

variable {L : Type*} [Field L] [Valued L ℝ≥0] [CompleteSpace L]
local notation "v" => (Valued.v : Valuation L ℝ≥0)
local notation "A" => (Valuation.valuationSubring (Valued.v : Valuation L ℝ≥0))

/-- Adic completeness in a principal ideal of a complete rank-one valuation
ring. No uniformizer or discrete value group is required. -/
theorem valuedIntegers_principalAdicComplete
    (π : L) (hπ : v π < 1) (hπ₀ : v π ≠ 0) :
    IsAdicComplete (Ideal.span {(⟨π,hπ.le⟩ : A)}) A := by
  let πA : A := ⟨π,hπ.le⟩
  have small {b : ℝ≥0} (hb : b ≠ 0) : ∃ n : ℕ, (v π)^n < b :=
    exists_pow_lt_of_lt_one (pos_iff_ne_zero.mpr hb) hπ
  have dval (n : ℕ) (x : A) : x ∈ Ideal.span {πA^n} ↔ v (x:L) ≤ (v π)^n := by
    rw [Ideal.mem_span_singleton]
    constructor
    · rintro ⟨c, rfl⟩
      change v (π^n * (c:L)) ≤ (v π)^n
      rw [map_mul,map_pow,mul_le_iff_le_one_right (pow_pos (zero_lt_iff.mpr hπ₀) _)]
      exact c.property
    · intro hx
      have hq : v ((x:L)/π^n) ≤ 1 := by
        rw [map_div₀,map_pow,div_le_iff₀ (pow_pos (zero_lt_iff.mpr hπ₀) _),one_mul]
        exact hx
      refine ⟨⟨(x:L)/π^n,hq⟩,?_⟩
      apply Subtype.ext
      change (x:L) = π^n * ((x:L)/π^n)
      have hp : π ≠ 0 := (Valuation.ne_zero_iff v).mp hπ₀
      rw [← mul_div_assoc, mul_div_cancel_left₀ _ (pow_ne_zero _ hp)]
  have powIdeal (n : ℕ) (x : A) : x ∈ (Ideal.span {πA})^n ↔ v (x:L) ≤ (v π)^n := by
    rw [Ideal.span_singleton_pow]
    exact dval n x
  have closedBall (n : ℕ) : IsClosed {x : L | v x ≤ (v π)^n} := by
    have h := Valued.isClosed_closedBall L (Valuation.restrict v (π^n))
    convert h using 1
    ext x
    simp only [Set.mem_ofPred_eq]
    rw [Valuation.restrict_le_iff v,map_pow]
  refine { toIsHausdorff := ⟨?_⟩, toIsPrecomplete := ⟨?_⟩ }
  · intro x hx
    apply Subtype.ext
    change (x:L)=0
    by_contra h
    obtain ⟨n,hn⟩ := small ((Valuation.ne_zero_iff v).mpr h)
    have hxn := hx n
    rw [SModEq.zero,← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one,powIdeal] at hxn
    exact hn.not_ge hxn
  · intro f hf
    have H {i j : ℕ} (h : i ≤ j) :
        v ((f i:L)-(f j:L)) ≤ (v π)^i := by
      have hh := hf h
      rw [SModEq.sub_mem,← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one,powIdeal] at hh
      exact hh
    have C : CauchySeq (fun n => (f n:L)) := by
      rw [CauchySeq, Valued.cauchy_iff]
      refine ⟨inferInstance,?_⟩
      intro γ
      have hγ : embedding γ.val ≠ 0 := fun he =>
        γ.ne_zero (embedding_strictMono.injective (he.trans (map_zero embedding).symm))
      obtain ⟨N,hN⟩ := small hγ
      refine ⟨(fun i => (f i:L)) '' Set.Ici N, ?_,?_⟩
      · rw [Filter.mem_map]
        exact Filter.mem_of_superset (Ici_mem_atTop N) fun i hi => ⟨i,hi,rfl⟩
      · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
        apply (Valuation.restrict_lt_iff_lt_embedding _).mpr
        rcases le_total i j with hij|hji
        · rw [Valuation.map_sub_swap v]
          exact ((H hij).trans (pow_le_pow_right_of_le_one' hπ.le hi)).trans_lt hN
        · exact ((H hji).trans (pow_le_pow_right_of_le_one' hπ.le hj)).trans_lt hN
    obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete C
    have hyn : v y ≤ 1 := by
      have ht : IsClosed {y : L | v y ≤ 1} := by
        simpa only [pow_zero] using closedBall 0
      exact ht.mem_of_tendsto hy (Eventually.of_forall fun i => (f i).property)
    refine ⟨⟨y,hyn⟩,?_⟩
    intro i
    rw [SModEq.sub_mem,← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one,powIdeal]
    change v ((f i:L)-y) ≤ (v π)^i
    exact ((closedBall i).preimage (continuous_const.sub continuous_id)).mem_of_tendsto
      hy (eventually_atTop.mpr ⟨i,fun j hj => H hj⟩)



section Padic

variable (p : ℕ) [hp : Fact p.Prime]

theorem cpInt_prime_lt_one :
    (PadicComplex.valued p).v (p : ℂ_[p]) < 1 := by
  rw [PadicComplex.valuation_p p]
  have H : (1 : ℝ≥0) < p := by exact_mod_cast hp.out.one_lt
  exact (div_lt_iff₀ (zero_lt_one.trans H)).2 (by simpa using H)

theorem cpInt_prime_nonunit : ¬ IsUnit (p : 𝓞_ℂ_[p]) := by
  have h : (p : 𝓞_ℂ_[p]) ∈ IsLocalRing.maximalIdeal 𝓞_ℂ_[p] := by
    change (p : (PadicComplex.valued p).v.valuationSubring) ∈
      IsLocalRing.maximalIdeal ((PadicComplex.valued p).v.valuationSubring)
    exact (Valuation.mem_maximalIdeal_iff ℂ_[p] (PadicComplex.valued p).v).2
      (cpInt_prime_lt_one p)
  exact h

theorem cpInt_adicComplete :
    IsAdicComplete (Ideal.span {(p : 𝓞_ℂ_[p])}) 𝓞_ℂ_[p] := by
  have hp0 : (PadicComplex.valued p).v (p : ℂ_[p]) ≠ 0 :=
    (Valuation.ne_zero_iff (PadicComplex.valued p).v).mpr (by exact_mod_cast hp.out.ne_zero)
  exact valuedIntegers_principalAdicComplete (p : ℂ_[p]) (cpInt_prime_lt_one p) hp0

end Padic

end
end StrongRudin.FixedPivot.FontaineSource

#print axioms StrongRudin.FixedPivot.FontaineSource.valuedIntegers_principalAdicComplete

#print axioms StrongRudin.FixedPivot.FontaineSource.cpInt_adicComplete
