import StrongRudin.DyadicSelectedLocalField
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace

namespace StrongRudin.Numeric
open IsDedekindDomain IsLocalRing Filter WithZero
open scoped NumberField Topology
noncomputable section

/-- Reducing an algebraic integer in the completion gives exactly the
same quotient kernel as reducing at the given global prime, and every
residue is hit. Uses valuation density and a denominator prime to the
chosen place, not a local/global field-degree comparison. -/
theorem completion_residue_finite {F : Type*} [Field F] [NumberField F]
    (w : HeightOneSpectrum (𝓞 F)) :
    Finite (ResidueField (w.adicCompletionIntegers F)) := by
  let B := 𝓞 F
  let L := w.adicCompletion F
  let O := w.adicCompletionIntegers F
  let W : Valuation L ℤᵐ⁰ := Valued.v
  let q := Ideal.Quotient.mk w.asIdeal
  let j : B →+* ResidueField O := (residue O).comp (algebraMap B O)
  have hker (a : B) : j a = 0 ↔ a ∈ w.asIdeal := by
    change Ideal.Quotient.mk (maximalIdeal O) (algebraMap B O a) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have ha : algebraMap B O a ∈ maximalIdeal O ↔
        W ((algebraMap B O a : O):L) < 1 := Valuation.mem_maximalIdeal_iff L W
    have hv : W ((algebraMap B O a : O):L) = w.intValuation a :=
      (w.valuedAdicCompletion_eq_valuation (K:=F) a).trans
        (w.valuation_of_algebraMap (K:=F) a)
    refine ha.trans ?_
    rw [hv]
    exact w.intValuation_lt_one_iff_mem a
  let j₀ : B ⧸ w.asIdeal →+* ResidueField O := Ideal.Quotient.lift _ j (fun b hb => (hker b).mpr hb)
  have surj : Function.Surjective j₀ := by
    intro r
    obtain ⟨x,hx⟩ := residue_surjective r
    let N : Set L := {y | W (y-(x:L)) < 1}
    have hN : N ∈ 𝓝 (x:L) := by
      refine Valued.mem_nhds.mpr ⟨1,?_⟩
      intro y hy
      change W (y-(x:L)) < 1
      have h := (Valuation.restrict_lt_iff_lt_embedding W).mp hy
      simpa using h
    obtain ⟨y,hy⟩ := (w.denseRange_algebraMap F).mem_nhds hN
    let Y := algebraMap F L y
    have hy' : W (Y-(x:L)) < 1 := hy
    have hyint : W Y ≤ 1 := by
      have h := W.map_add (Y-(x:L)) (x:L)
      rw [sub_add_cancel] at h
      exact h.trans (max_le hy'.le x.property)
    let y₀ : O := ⟨Y,hyint⟩
    have hval : w.valuation F y ≤ 1 := by
      have he := w.valuedAdicCompletion_eq_valuation' y
      change W Y = _ at he
      rwa [← he]
    have hres : residue O y₀ = r := by
      apply Eq.trans _ hx
      apply Ideal.Quotient.eq.mpr
      exact (Valuation.mem_maximalIdeal_iff L W).mpr hy'
    obtain ⟨a,d,h⟩ := w.exists_primeCompl_mul_eq_of_integer y hval
    have hprod : algebraMap B O a = y₀*algebraMap B O (d:B) := by
      apply Subtype.ext
      change algebraMap B L a = Y * algebraMap B L (d:B)
      simp only [IsScalarTower.algebraMap_apply B F L,Y,← map_mul]
      exact congrArg (algebraMap F L) h.symm
    have hmul : j a = r*j (d:B) := by
      change residue O (algebraMap B O a) = r*residue O (algebraMap B O (d:B))
      rw [hprod,map_mul,hres]
    let : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
    let : Field (B ⧸ w.asIdeal) := Ideal.Quotient.field w.asIdeal
    have jnz : j (d:B) ≠ 0 := fun he => d.property ((hker _).mp he)
    refine ⟨q a / q (d:B),?_⟩
    rw [map_div₀]
    change j a / j (d:B) = r
    exact (div_eq_iff jnz).mpr hmul
  let : Finite (B ⧸ w.asIdeal) := w.asIdeal.finiteQuotientOfFreeOfNeBot w.ne_bot
  exact Finite.of_surjective _ surj

#print axioms StrongRudin.Numeric.completion_residue_finite

end
end StrongRudin.Numeric
