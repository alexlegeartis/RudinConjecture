import StrongRudin.MinorColumns
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Extraction of a nonzero integral minor. We store the transpose so
each polynomial or sign is a row. The columns index selected hits. -/
noncomputable section
namespace StrongRudin
open Finset

section Extract
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K : ℕ}

private theorem det_expand (M : Matrix ι (Fin K) ℝ) (B : Matrix (Fin K) ι ℝ) :
    (M*B).det = ∑ f : ι → Fin K,
      (Matrix.of fun i j => M i (f j)).det * ∏ j, B (f j) j := by
  simp only [Matrix.det_apply', Matrix.mul_apply, prod_univ_sum, mul_sum,
    Fintype.piFinset_univ, Matrix.of_apply]
  rw [sum_comm]
  simp only [prod_mul_distrib, ← mul_assoc, sum_mul]

/-- Independent integer vectors admit a nonsingular restriction to as
many coordinates as vectors. Expand the determinant of a right inverse. -/
theorem nonzero_restriction (A : ι → Fin K → ℤ)
    (ind : LinearIndependent ℝ (fun i j => (A i j : ℝ))) :
    ∃ f : ι → Fin K, Function.Injective f ∧
      (Matrix.of fun i j => A i (f j)).det ≠ 0 := by
  classical
  let M : Matrix ι (Fin K) ℝ := Matrix.of fun i j => (A i j : ℝ)
  let L := Fintype.linearCombination ℝ (fun i => M i)
  have inj : Function.Injective L := ind.fintypeLinearCombination_injective
  obtain ⟨g,hg⟩ := L.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr inj)
  let B : Matrix (Fin K) ι ℝ := Matrix.of fun k j => g (Pi.single k 1) j
  have eq : M * B = 1 := by
    ext i j
    have ev : g (M i) = Pi.single i 1 := by
      have h := DFunLike.congr_fun hg (Pi.single i 1)
      simpa only [LinearMap.comp_apply,L,Fintype.linearCombination_apply_single,
        one_smul, LinearMap.id_apply] using h
    have dec : (∑ k, M i k • (Pi.single k 1 : Fin K → ℝ)) = M i := by
      ext t
      simp [Finset.sum_apply,Pi.single_apply]
    have e := congrFun ((congrArg g dec).trans ev) j
    simpa only [Matrix.mul_apply, B, Matrix.of_apply, map_sum, map_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.one_apply, Pi.single_apply,
      eq_comm] using e
  have h := det_expand M B
  rw [eq,Matrix.det_one] at h
  obtain ⟨f,_,hf⟩ := exists_ne_zero_of_sum_ne_zero (h.symm.trans_ne one_ne_zero)
  have nz := left_ne_zero_of_mul hf
  refine ⟨f,?_,?_⟩
  · intro i j he
    by_contra ne
    exact nz (Matrix.det_zero_of_column_eq ne (fun k => by simp [he]))
  · intro zero
    apply nz
    have z := congrArg (Int.castRingHom ℝ) zero
    rw [RingHom.map_det, map_zero] at z
    exact z

end Extract

namespace RootData
variable {K : ℕ} {q a : ℤ} (d : RootData K q a)

abbrev Index (S : Finset ℕ) := Fin 6 ⊕ ↥S

def entry (S : Finset ℕ) : Index S → Fin K → ℤ :=
  Sum.elim (fun j i => d.x i * (d.n i:ℤ)^j.val) (fun p => d.sign p)

def minor (S : Finset ℕ) (f : Index S → Fin K) : Matrix (Index S) (Index S) ℤ :=
  Matrix.of fun i j => d.entry S i (f j)

theorem minor_order {S : Finset ℕ} (hk : 249 ≤ K) (hc : S.card = K-11) :
    Fintype.card (Index S) = K-5 := by
  unfold Index
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe]
  omega

theorem entry_independent {S : Finset ℕ}
    (h : LinearIndepOn ℝ d.combined (selected S)) :
    LinearIndependent ℝ (fun (i : Index S) j => (d.entry S i j:ℝ)) := by
  let tag : Index S → selected S := Sum.elim
    (fun i => ⟨Sum.inl i,Or.inl ⟨i,rfl⟩⟩)
    (fun p => ⟨Sum.inr p.val,Or.inr ⟨p.val,p.property,rfl⟩⟩)
  have inj : Function.Injective tag := by
    intro i j e
    have t := congrArg Subtype.val e
    rcases i with i|i <;> rcases j with j|j <;> simp [tag] at t ⊢
    · exact t
    · exact t
  have hi : LinearIndependent ℝ (fun i : selected S => d.combined i) := h
  have same : (fun (i : Index S) j => (d.entry S i j:ℝ)) =
      (fun i : selected S => d.combined i) ∘ tag := by
    funext i j
    rcases i with i|i <;> simp [entry,tag,combined,column,polyColumn]
  rw [same]
  exact hi.comp tag inj

/-- The selected minor is an actual nonzero integer determinant. -/
theorem nonzero_minor (hk : 249 ≤ K) (coarse : K ≤ 8*d.Q.primeFactors.card) :
    ∃ S : Finset ℕ, S ⊆ d.oddFactors ∧ S.card = K-11 ∧
      ∃ f : Index S → Fin K, Function.Injective f ∧ (d.minor S f).det ≠ 0 := by
  obtain ⟨S,sub,card,ind⟩ := d.minor_columns hk coarse
  obtain ⟨f,inj,nz⟩ := nonzero_restriction (d.entry S) (d.entry_independent ind)
  exact ⟨S,sub,card,f,inj,nz⟩

end RootData
end StrongRudin
