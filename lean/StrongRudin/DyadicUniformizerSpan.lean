import StrongRudin.DyadicUniformizerDigits
import StrongRudin.DyadicRestrictedValuation
import Mathlib.Topology.Algebra.Module.FiniteDimension

namespace StrongRudin.Numeric
open Filter WithZero MonoidWithZeroHom.ValueGroup₀
open scoped Topology

/-- Block approximation by the first e powers of a uniformizer forces
them to span: their finite-dimensional span over the complete residue
lift is a closed subspace of the selected field. -/
theorem uniformizer_powers_span_of_blocks
    {U T : Type*} [NontriviallyNormedField U] [CompleteSpace U]
    [Field T] [Valued T ℤᵐ⁰] [T2Space T] [Algebra U T] [ContinuousSMul U T]
    (π : T) (e : ℕ) (w : U)
    (hwl : (Valued.v : Valuation T ℤᵐ⁰) (algebraMap U T w) < 1)
    (hw₀ : (Valued.v : Valuation T ℤᵐ⁰) (algebraMap U T w) ≠ 0)
    (approx : ∀ (N : ℕ) (x : T), (Valued.v : Valuation T ℤᵐ⁰) x ≤ 1 →
      ∃ (c : Fin e → U) (r : T), (Valued.v : Valuation T ℤᵐ⁰) r ≤ 1 ∧
        x = (∑ i : Fin e, algebraMap U T (c i) * π^i.val) + (algebraMap U T w)^N*r) :
    Submodule.span U (Set.range fun i : Fin e => π^i.val) = ⊤ := by
  let W : Valuation T ℤᵐ⁰ := Valued.v
  let q := algebraMap U T w
  let Span := Submodule.span U (Set.range fun i : Fin e => π^i.val)
  let : FiniteDimensional U Span := FiniteDimensional.span_of_finite U (Set.finite_range _)
  have cl : IsClosed (Span : Set T) := Submodule.closed_of_finiteDimensional Span
  have int_mem (x : T) (hx : W x ≤ 1) : x ∈ Span := by
    change x ∈ (Span : Set T)
    rw [← cl.closure_eq]
    apply mem_closure_iff_nhds.mpr
    intro S hS
    obtain ⟨γ,hγ⟩ := Valued.mem_nhds.mp hS
    have hr : embedding γ.val ≠ 0 := fun e =>
      γ.ne_zero (embedding_strictMono.injective (e.trans (map_zero embedding).symm))
    obtain ⟨N,hN⟩ := discrete_valuation_powers_cofinal hwl hw₀ hr
    obtain ⟨c,r,hri,hh⟩ := approx N x hx
    let y := ∑ i : Fin e, algebraMap U T (c i) * π^i.val
    have hy : y ∈ Span := by
      apply Span.sum_mem
      intro i _
      rw [← Algebra.smul_def]
      exact Span.smul_mem (c i) (Submodule.subset_span ⟨i,rfl⟩)
    have clos : W (y-x) < embedding γ.val := by
      change x = y + q^N*r at hh
      rw [show y-x = -(q^N*r) by rw [hh]; ring, Valuation.map_neg W,map_mul,map_pow]
      exact (mul_le_of_le_one_right zero_le hri).trans_lt hN
    exact ⟨y,hγ ((Valuation.restrict_lt_iff_lt_embedding W).mpr clos),hy⟩
  apply top_unique
  intro x _
  by_cases hx : x = 0
  · rw [hx]; exact Span.zero_mem
  have hW0 : W x ≠ 0 := (W.ne_zero_iff).mpr hx
  obtain ⟨N,hN⟩ := discrete_valuation_powers_cofinal hwl hw₀ (inv_ne_zero hW0)
  have hh : W (q^N*x) ≤ 1 := by
    rw [map_mul,map_pow]
    exact (mul_le_mul_of_nonneg_right hN.le zero_le).trans_eq (inv_mul_cancel₀ hW0)
  have hwi : w ≠ 0 := fun h => hw₀ (by simp [h])
  have hs := Span.smul_mem (w^N)⁻¹ (int_mem _ hh)
  rw [Algebra.smul_def,map_inv₀,map_pow,← mul_assoc,
    inv_mul_cancel₀ (pow_ne_zero _ ((_root_.map_ne_zero _).mpr hwi)),one_mul] at hs
  change x ∈ Span
  exact hs

#print axioms StrongRudin.Numeric.uniformizer_powers_span_of_blocks

end StrongRudin.Numeric
