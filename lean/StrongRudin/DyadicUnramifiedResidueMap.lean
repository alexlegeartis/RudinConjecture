import StrongRudin.DyadicUnramifiedChosen

namespace StrongRudin.Numeric
open Polynomial IsLocalRing WithZero
open scoped IntermediateField
noncomputable section

/-- The integers of the actual primitive Hensel intermediate surject onto
the selected field's residue field. This uses polynomial lifting from the
primitive generator, and the same compatible local map on integers. -/
theorem primitive_lift_residue_surj
    {K T : Type*} [Field K] [Field T] [Algebra K T]
    (V : Valuation K ℤᵐ⁰) (W : Valuation T ℤᵐ⁰)
    (r : ℕ) (hr : r ≠ 0) (hscale : ∀ x, W (algebraMap K T x) = V x^r)
    (b : W.valuationSubring)
    (hgen :
      let i := integerLocalMap V W (algebraMap K T) r hscale
      let _ : Algebra V.valuationSubring W.valuationSubring := i.toAlgebra
      let _ : IsLocalHom (algebraMap V.valuationSubring W.valuationSubring) :=
        integerLocalMap_isLocal V W (algebraMap K T) r hr hscale
      IsIntegral (ResidueField V.valuationSubring) (residue W.valuationSubring b) ∧
        (ResidueField V.valuationSubring)⟮residue W.valuationSubring b⟯ = ⊤)
    (VU : Valuation K⟮(b:T)⟯ ℤᵐ⁰)
    (hU : ∀ x, W (algebraMap K⟮(b:T)⟯ T x) = VU x^r) :
    ∀ y : W.valuationSubring, ∃ a : VU.valuationSubring,
      residue W.valuationSubring (integerLocalMap VU W (algebraMap _ _) r hU a) =
        residue W.valuationSubring y := by
  let A := V.valuationSubring
  let B := W.valuationSubring
  let i := integerLocalMap V W (algebraMap K T) r hscale
  let : Algebra A B := i.toAlgebra
  let : IsLocalHom (algebraMap A B) :=
    integerLocalMap_isLocal V W (algebraMap K T) r hr hscale
  let U := K⟮(b:T)⟯
  let iU := integerLocalMap VU W (algebraMap U T) r hU
  obtain ⟨hint,hprim⟩ := hgen
  intro y
  have hy : residue B y ∈ Algebra.adjoin (ResidueField A) {residue B b} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hint.isAlgebraic,hprim]
    trivial
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hy
  obtain ⟨q,hq⟩ := hy
  obtain ⟨Q,hQ⟩ := Polynomial.map_surjective (residue A) residue_surjective q
  let z : B := aeval b Q
  have hz : residue B z = residue B y := by
    change residue B (aeval b Q) = residue B y
    rw [map_aeval_eq_aeval_map (ψ:=residue B) (φ:=residue A) rfl Q b,hQ]
    exact hq
  have hcomm : (algebraMap B T).comp (algebraMap A B) =
      (algebraMap K T).comp (algebraMap A K) := rfl
  have hzEval : (z:T) = aeval (b:T) (Q.map (algebraMap A K)) :=
    map_aeval_eq_aeval_map (ψ:=algebraMap B T) (φ:=algebraMap A K) hcomm.symm Q b
  have hzMem : (z:T) ∈ U := by
    rw [hzEval]
    exact IntermediateField.algebra_adjoin_le_adjoin _ _ (aeval_mem_adjoin_singleton _ _)
  let u : U := ⟨z,hzMem⟩
  have hu : VU u ≤ 1 := by
    by_contra! H
    have hh := one_lt_pow₀ H hr
    rw [← hU] at hh
    exact hh.not_ge z.property
  refine ⟨⟨u,hu⟩,?_⟩
  have heq : iU (⟨u,hu⟩:VU.valuationSubring) = z := by
    ext
    rfl
  change residue B (iU ⟨u,hu⟩) = residue B y
  rw [heq,hz]

#print axioms StrongRudin.Numeric.primitive_lift_residue_surj

end
end StrongRudin.Numeric
