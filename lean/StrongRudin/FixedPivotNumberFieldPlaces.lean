import StrongRudin.FixedPivotPlaceWeights
import Mathlib.NumberTheory.NumberField.ProductFormula

namespace StrongRudin.FixedPivot
open Real Finset
open scoped NumberField
noncomputable section

namespace GlobalFinitePlaces
variable {F : Type*} [Field F] [NumberField F]

/-- The contraction of the place ideal to the rational integers. -/
def contractedIdeal (v : NumberField.FinitePlace F) : Ideal ℤ :=
  Ideal.under ℤ v.maximalIdeal.asIdeal

def rationalPrime (v : NumberField.FinitePlace F) : ℕ :=
  (Submodule.IsPrincipal.generator (contractedIdeal v)).natAbs

theorem rationalPrime_prime (v : NumberField.FinitePlace F) :
    (rationalPrime v).Prime := by
  have := v.maximalIdeal.isPrime
  let _ : (contractedIdeal v).IsPrime :=
    Ideal.IsPrime.comap (algebraMap ℤ (𝓞 F))
  exact Int.prime_iff_natAbs_prime.mp
    (Submodule.IsPrincipal.prime_generator_of_isPrime (contractedIdeal v)
      (Ideal.under_ne_bot ℤ v.maximalIdeal.ne_bot))

private theorem rationalPrime_span (v : NumberField.FinitePlace F) :
    Ideal.span {(rationalPrime v : ℤ)} = contractedIdeal v :=
  (Int.span_natAbs _).trans (Ideal.span_singleton_generator _)

private theorem rationalPrime_dvd_iff (v : NumberField.FinitePlace F) (n : ℕ) :
    rationalPrime v ∣ n ↔ (n:(𝓞 F)) ∈ v.maximalIdeal.asIdeal := by
  rw [← Int.ofNat_dvd,← Ideal.mem_span_singleton, rationalPrime_span,contractedIdeal,
    Ideal.under,Ideal.mem_comap,map_natCast]

private theorem rationalPrime_own_lt_one (v : NumberField.FinitePlace F) :
    v (rationalPrime v:F) < 1 := by
  rw [← v.norm_embedding_eq]
  simpa only [map_natCast] using
    (NumberField.FinitePlace.norm_lt_one_iff_mem F v.maximalIdeal
      (rationalPrime v:(𝓞 F))).mpr ((rationalPrime_dvd_iff v _).mp dvd_rfl)

private theorem rationalPrime_other_eq_one (v : NumberField.FinitePlace F) (p : ℕ)
    (hp : p.Prime) (h : rationalPrime v ≠ p) :
    v (p:F) = 1 := by
  have mem : (p:(𝓞 F)) ∉ v.maximalIdeal.asIdeal := by
    intro hm
    rcases (Nat.dvd_prime hp).mp ((rationalPrime_dvd_iff v p).mpr hm) with ho|he
    · exact (rationalPrime_prime v).ne_one ho
    · exact h he
  rw [← v.norm_embedding_eq]
  simpa only [map_natCast] using
    (NumberField.FinitePlace.norm_eq_one_iff_notMem F v.maximalIdeal (p:(𝓞 F))).mpr mem

/-- Real number-field places from Mathlib, not abstract local data.
The weights and logs are still the normalized definitions of the
finite-place construction, where no completion-degree axiom is needed
to normalize a rational prime fiber. -/
def ofNumberField (F : Type*) [Field F] [NumberField F] :
    GlobalFinitePlaces F (NumberField.FinitePlace F) where
  degree := Module.finrank ℚ F
  degree_pos := Module.finrank_pos
  abv := fun v x => v x
  prime := rationalPrime
  isPrime := rationalPrime_prime
  positive := fun v {x} hx => (NumberField.FinitePlace.pos_iff (w := v) (x := x)).mpr hx
  mul := map_mul
  neg := map_neg_eq_map
  triangle := NumberField.FinitePlace.add_le
  support_finite := NumberField.FinitePlace.hasFiniteMulSupport
  prime_lt_one := rationalPrime_own_lt_one
  other_prime_unit := rationalPrime_other_eq_one
  finite_norm_prime p hp := by
    have hp0 : (p:F) ≠ 0 := by exact_mod_cast hp.ne_zero
    rw [NumberField.FinitePlace.prod_eq_inv_abs_norm hp0,Algebra.norm_natCast ℚ]
    push_cast
    rw [abs_of_nonneg (by positivity)]

/-- The product formula in exactly the weighted log conventions passed
to the fixed-pivot place list. Infinite places use their real/complex
multiplicity, not an unweighted list of representatives. -/
theorem product_formula_finite_window {x : F} (hx : x ≠ 0)
    (S : Finset (NumberField.FinitePlace F))
    (hS : (fun v : NumberField.FinitePlace F => v x).mulSupport ⊆ S) :
    ((∑ w : NumberField.InfinitePlace F, (w.mult:ℝ)*log ‖w.embedding x‖) /
      Module.finrank ℚ F) +
      (∑ v ∈ S, (ofNumberField F).mass v*(ofNumberField F).normalized v x) = 0 := by
  classical
  have an w : (NumberField.InfinitePlace.mult (K := F) w : ℝ) * log ‖w.embedding x‖ =
      log (w x ^ w.mult) := by
    rw [log_pow,w.norm_embedding_eq]
  have posArch (w : NumberField.InfinitePlace F) : 0 < w x ^ w.mult :=
    pow_pos (by
      rw [← w.norm_embedding_eq]
      exact norm_pos_iff.mpr (fun he => hx (w.embedding.injective (he.trans (map_zero _).symm)))) _
  have posfin (v : NumberField.FinitePlace F) : 0 < v x :=
    NumberField.FinitePlace.pos_iff.mpr hx
  have hnum : ∑ w : NumberField.InfinitePlace F, (w.mult:ℝ)*log ‖w.embedding x‖ =
      log (∏ w : NumberField.InfinitePlace F, w x^w.mult) := by
    rw [log_prod (fun w _ => (posArch w).ne')]
    exact sum_congr rfl (fun w _ => an w)
  have hprodfin : (∏ v ∈ S, v x) = ∏ᶠ v : NumberField.FinitePlace F, v x := by
    exact (finprod_eq_prod_of_mulSupport_subset _ hS).symm
  have prodPos₁ : 0 < ∏ w : NumberField.InfinitePlace F, w x^w.mult :=
    prod_pos (fun w _ => posArch w)
  have prodPos₂ : 0 < ∏ v ∈ S, v x := prod_pos (fun v _ => posfin v)
  have fact : (∏ w : NumberField.InfinitePlace F, w x^w.mult) * (∏ v ∈ S, v x) = 1 := by
    rw [hprodfin]
    exact NumberField.prod_abs_eq_one hx
  have hlog : log (∏ w : NumberField.InfinitePlace F, w x^w.mult) +
      log (∏ v ∈ S, v x) = 0 := by
    rw [← log_mul prodPos₁.ne' prodPos₂.ne',fact,log_one]
  have hf : (∑ v ∈ S,(ofNumberField F).mass v*(ofNumberField F).normalized v x) =
      log (∏ v ∈ S, v x)/(Module.finrank ℚ F:ℝ) := by
    simp only [(ofNumberField F).mass_normalized]
    change ∑ v ∈ S, log (v x)/(Module.finrank ℚ F:ℝ) = _
    simp only [div_eq_mul_inv,←sum_mul]
    rw [log_prod (fun v _ => (posfin v).ne')]
  rw [hnum,hf,← add_div,hlog,zero_div]

end GlobalFinitePlaces
end
end StrongRudin.FixedPivot

#print axioms StrongRudin.FixedPivot.GlobalFinitePlaces.ofNumberField
#print axioms StrongRudin.FixedPivot.GlobalFinitePlaces.product_formula_finite_window
