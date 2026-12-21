import StrongRudin.DyadicUnramifiedChosen

namespace StrongRudin.Numeric
open Polynomial WithZero IsLocalRing
open scoped IntermediateField
noncomputable section

/-- Normalize the already integral polynomial on the unramified lift
by division through its monic lifted residue polynomial. The coefficient
ring of the remainder is still O_K, and its length is the residue degree. -/
theorem integral_residue_lift_power_expansion
    {K T : Type*} [Field K] [Field T] [Algebra K T]
    (V : Valuation K ℤᵐ⁰) (W : Valuation T ℤᵐ⁰)
    [Algebra V.valuationSubring W.valuationSubring]
    [IsLocalHom (algebraMap V.valuationSubring W.valuationSubring)]
    (compat : ∀ a : V.valuationSubring,
      (algebraMap V.valuationSubring W.valuationSubring a : T) = algebraMap K T (a:K))
    (intRestrict : ∀ a : K, W (algebraMap K T a) ≤ 1 → V a ≤ 1)
    (b : W.valuationSubring) (P : V.valuationSubring[X]) (hm : P.Monic)
    (hp : P.map (residue V.valuationSubring) =
      minpoly (ResidueField V.valuationSubring) (residue W.valuationSubring b))
    (hroot : aeval b P = 0)
    (y : K⟮(b:T)⟯) (hy : W (y:T) ≤ 1) :
    ∃ c : Fin P.natDegree → V.valuationSubring,
      (y:T) = ∑ i, algebraMap K T (c i:K) * (b:T)^i.val := by
  let A := V.valuationSubring
  let B := W.valuationSubring
  let : IsIntegrallyClosed A := (Valuation.valuationSubring.integers V).isIntegrallyClosed
  let : Algebra A T := ((algebraMap K T).comp (algebraMap A K)).toAlgebra
  let : IsScalarTower A K T := IsScalarTower.of_algebraMap_eq fun a => rfl
  let : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq fun a => (compat a).symm
  have H := residue_lift_minpoly (K:=K) (L:=T) P b hm hp hroot
  change minpoly K (b:T) = P.map (algebraMap A K) at H
  have hint : IsIntegral K (b:T) := by
    apply minpoly.ne_zero_iff.mp
    rw [H]
    exact (hm.map _).ne_zero
  have hdegree : (minpoly K (b:T)).natDegree =
      (minpoly (ResidueField A) (residue B b)).natDegree := by
    rw [H,hm.natDegree_map,← hp,hm.natDegree_map]
  have hp1 : P ≠ 1 := by
    intro he
    have hn := minpoly.ne_one K (b:T)
    apply hn
    simp [H,he]
  obtain ⟨Q,hQ⟩ :=
    residue_lift_integers_generated V W compat b hint hdegree intRestrict y hy
  let R := Q %ₘ P
  have hR : R.natDegree < P.natDegree := natDegree_modByMonic_lt Q hm hp1
  have hr : aeval b R = aeval b Q := aeval_modByMonic_eq_self_of_root hroot
  have S := congrArg (algebraMap B T) (aeval_eq_sum_range' hR b)
  rw [hr] at S
  change (aeval b Q : T) = _ at S
  rw [hQ] at S
  refine ⟨fun i => R.coeff i.val,?_⟩
  have E : (∑ i : Fin P.natDegree, R.coeff i.val • b^i.val : B) =
      ∑ i ∈ Finset.range P.natDegree, R.coeff i • b^i :=
    Fin.sum_univ_eq_sum_range (fun i => R.coeff i • b^i) P.natDegree
  calc
    (y:T) = (algebraMap B T) (∑ i : Fin P.natDegree, R.coeff i.val • b^i.val) := by
      exact S.trans (congrArg (algebraMap B T) E.symm)
    _ = ∑ i : Fin P.natDegree, algebraMap K T (R.coeff i.val:K) * (b:T)^i.val := by
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [Algebra.smul_def,map_mul,map_pow]
      exact congrArg (fun z : T => z * (b:T)^i.val) (compat _)

#print axioms StrongRudin.Numeric.integral_residue_lift_power_expansion

end
end StrongRudin.Numeric
