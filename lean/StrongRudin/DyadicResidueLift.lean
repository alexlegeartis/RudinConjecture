import StrongRudin.DyadicActualRatioTower
import Mathlib.RingTheory.Henselian
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.FieldTheory.Perfect
import Mathlib.Algebra.Order.Archimedean.Basic

namespace StrongRudin.Numeric
open Polynomial IsLocalRing Filter WithZero
open MonoidWithZeroHom.ValueGroup₀
open scoped IntermediateField Topology
noncomputable section

private theorem discrete_small_powers {a b : ℤᵐ⁰}
    (ha : a < 1) (ha₀ : a ≠ 0) (hb : b ≠ 0) :
    ∃ n : ℕ, a^n < b := by
  let n := b.log.natAbs+1
  have hl : a.log < 0 := by
    simpa using (WithZero.log_lt_log ha₀ (by simp : (1:ℤᵐ⁰) ≠ 0)).mpr ha
  have hb' : -(b.log.natAbs:ℤ) ≤ b.log := by
    rw [Int.natCast_natAbs]
    exact neg_abs_le _
  refine ⟨n,?_⟩
  rw [← WithZero.exp_log ha₀,← WithZero.exp_nsmul,Int.nsmul_eq_mul,
    ← WithZero.exp_log hb,WithZero.exp_lt_exp]
  have hmul := mul_le_mul_of_nonneg_left (show a.log ≤ -1 by omega)
    (show (0:ℤ) ≤ (n:ℤ) by positivity)
  calc
    (n:ℤ)*a.log ≤ (n:ℤ)*(-1) := hmul
    _ = -(b.log.natAbs:ℤ)-1 := by
      dsimp [n]
      push_cast
      ring
    _ < b.log := by omega

section Complete

variable {L : Type*} [Field L] [Valued L ℤᵐ⁰] [CompleteSpace L]

local notation "v" => (Valued.v : Valuation L ℤᵐ⁰)
local notation "A" => (Valuation.valuationSubring (Valued.v : Valuation L ℤᵐ⁰))
local notation "m" => (IsLocalRing.maximalIdeal A)

/-- For the restricted value group a uniformizer means the *largest* value below one;
the ambient integer value group need not be attained by this subfield. -/
theorem complete_valued_integers_adicComplete
    (π : L) (hπ : v π < 1) (hπ₀ : v π ≠ 0)
    (hmax : ∀ y : L, v y < 1 → v y ≤ v π) :
    IsAdicComplete m A := by
  let πA : A := ⟨π,hπ.le⟩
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
  have hm : m = Ideal.span {πA} := by
    ext x
    rw [← pow_one πA, dval, pow_one, Valuation.mem_maximalIdeal_iff L v]
    exact ⟨hmax _, fun hh => hh.trans_lt hπ⟩
  have powIdeal (n : ℕ) (x : A) : x ∈ m^n ↔ v (x:L) ≤ (v π)^n := by
    rw [hm, Ideal.span_singleton_pow]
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
    obtain ⟨n,hn⟩ := discrete_small_powers hπ hπ₀ ((Valuation.ne_zero_iff v).mpr h)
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
      obtain ⟨N,hN⟩ := discrete_small_powers hπ hπ₀ hγ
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

end Complete

open scoped IntermediateField

/-- Exact residue lifting step for the unramified part. It provides a monic lift of
the primitive residue minimal polynomial, lifting the actual generator with unit
derivative. The valuation-ring completeness and residue finite instances belong
to the concrete local field, not to the common global number field. -/
theorem full_residue_generator_lift
    {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [IsLocalRing A] [IsLocalRing B] [IsLocalHom (algebraMap A B)]
    [Finite (ResidueField B)] [HenselianRing B (maximalIdeal B)] :
    ∃ (P : A[X]) (b : B), P.Monic ∧
      P.map (residue A) = minpoly (ResidueField A) (residue B b) ∧
      (ResidueField A)⟮residue B b⟯ = ⊤ ∧
      aeval b P = 0 ∧ IsUnit (aeval b P.derivative) := by
  let A₀ := ResidueField A
  let B₀ := ResidueField B
  obtain ⟨β,hβ⟩ := Field.exists_primitive_element_of_finite_top A₀ B₀
  let p := minpoly A₀ β
  have hm : p.Monic := minpoly.monic (Algebra.IsIntegral.isIntegral β)
  obtain ⟨P,hP,-,hMonic⟩ := lifts_and_natDegree_eq_and_monic
    (f := residue A) (p := p) (Polynomial.map_surjective _ residue_surjective p) hm
  have maps (Q : A[X]) (b : B) :
      residue B (aeval b Q) = aeval (residue B b) (Q.map (residue A)) := by
    exact map_aeval_eq_aeval_map (ψ:=residue B) (φ:=residue A) rfl Q b
  obtain ⟨b₀,hb₀⟩ := residue_surjective β
  have rootmod : residue B (aeval b₀ P) = 0 := by
    rw [maps,hP,hb₀]
    exact minpoly.aeval _ _
  let : Finite A₀ := Finite.of_injective (algebraMap A₀ B₀) (RingHom.injective _)
  have hsep : aeval β p.derivative ≠ 0 :=
    (Algebra.IsSeparable.isSeparable A₀ β).aeval_derivative_ne_zero (minpoly.aeval _ _)
  have unitmod : IsUnit (Ideal.Quotient.mk (maximalIdeal B) (aeval b₀ P.derivative)) := by
    change IsUnit (residue B (aeval b₀ P.derivative))
    apply isUnit_iff_ne_zero.mpr
    rw [maps,← derivative_map,hP,hb₀]
    exact hsep
  let Q := P.map (algebraMap A B)
  have hd : Q.derivative.eval b₀ = aeval b₀ P.derivative := by
    rw [show Q = P.map (algebraMap A B) by rfl, derivative_map,eval_map]
    rfl
  have hval : Q.eval b₀ ∈ maximalIdeal B := by
    change (P.map (algebraMap A B)).eval b₀ ∈ maximalIdeal B
    rw [eval_map]
    exact Ideal.Quotient.eq_zero_iff_mem.mp rootmod
  obtain ⟨b,hb,hbmod⟩ := HenselianRing.is_henselian Q (hMonic.map _) b₀ hval
    (by rw [hd]; exact unitmod)
  have hres : residue B b = β := (Ideal.Quotient.eq.mpr hbmod).trans hb₀
  refine ⟨P,b,hMonic,?_,?_,?_,?_⟩
  · rwa [hres]
  · rwa [hres]
  · change (P.map (algebraMap A B)).eval b = 0 at hb
    rw [eval_map] at hb
    exact hb
  · apply (residue_ne_zero_iff_isUnit _).mp
    rw [maps,← derivative_map,hP,hres]
    exact hsep

#print axioms StrongRudin.Numeric.complete_valued_integers_adicComplete
#print axioms StrongRudin.Numeric.full_residue_generator_lift

end
end StrongRudin.Numeric
