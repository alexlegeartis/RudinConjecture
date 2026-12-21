import StrongRudin.DyadicBaseGeneratorValues
import StrongRudin.FixedPivotCompletionDegree

namespace StrongRudin.Numeric
open StrongRudin.FixedPivot IsDedekindDomain WithZero IsLocalRing
open scoped NumberField
noncomputable section

/-- The four binary coefficients in the primitive quadratic residue
basis cover the entire residue field, not just a subring of it. -/
theorem dyadic_four_residues {k : Type*} [Field k]
    (hc : Nat.card k=4) (htwo : (2:k)=0)
    {a : k} (ha : a^2-a-1=0) (x : k) :
    x=0 ∨ x=1 ∨ x=a ∨ x=a+1 := by
  classical
  have h0 : a≠0 := by
    intro h; rw [h] at ha
    norm_num at ha
  have h1 : a≠1 := by
    intro h; rw [h] at ha
    norm_num at ha
  have hp0 : a+1≠0 := by
    intro h
    apply h1
    linear_combination h-htwo
  have hp1 : a+1≠1 := by
    intro h
    apply h0
    linear_combination h
  have hpa : a+1≠a := by
    intro h
    apply (one_ne_zero : (1:k)≠0)
    linear_combination h
  let f : Fin 4 → k := ![0,1,a,a+1]
  have hf : Function.Injective f := by
    intro i j H
    fin_cases i <;> fin_cases j <;>
      simp_all [f, Ne.symm h0, Ne.symm h1, Ne.symm hp0, Ne.symm hp1, Ne.symm hpa]
  let : Finite k := Nat.finite_of_card_ne_zero (by simp [hc])
  let : Fintype k := Fintype.ofFinite _
  have hcf : Fintype.card (Fin 4)=Fintype.card k := by rw [← (Nat.card_eq_fintype_card (α:=k)),hc,Fintype.card_fin]
  obtain ⟨i,hi⟩ := hf.surjective_of_finite (Fintype.equivOfCardEq hcf) x
  fin_cases i <;> simp_all [f]

set_option maxHeartbeats 900000 in
/-- The residue four-digit lemma applies to the actual completion, using
the global residue equivalence and the true inertia degree. -/
theorem actual_dyadic_four_digits
    {K : Type*} [Field K] [NumberField K]
    (v : HeightOneSpectrum (𝓞 K)) [v.asIdeal.LiesOver dyadicPrime]
    (hf : v.asIdeal.inertiaDeg ℤ=2)
    (hbase : (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰) 2=exp (-4:ℤ))
    {a : v.adicCompletion K} (ha : a^2-a-1=0)
    (x : v.adicCompletionIntegers K) :
    ∃ (i j : Fin 2), (Valued.v : Valuation (v.adicCompletion K) ℤᵐ⁰)
      ((x:v.adicCompletion K)-((i.val:v.adicCompletion K)+j.val*a)) < 1 := by
  let L := v.adicCompletion K
  let O := v.adicCompletionIntegers K
  let V : Valuation L ℤᵐ⁰ := Valued.v
  let q := residue O
  have h2lt : V (2:L)<1 := by rw [hbase,← exp_zero]; exact exp_lt_exp.mpr (by decide)
  have H : V a=1 := by
    have E : a^2=a+1 := by linear_combination ha
    rcases lt_trichotomy (V a) 1 with lt|eq|gt
    · have T : V (a^2)=1 := by rw [E]; simpa using V.map_add_eq_of_lt_right (y:=(1:L)) (by simpa using lt)
      rw [map_pow] at T
      have S := pow_lt_one₀ zero_le lt (by decide : (2:ℕ) ≠ 0)
      exact (lt_irrefl _ (T ▸ S)).elim
    · exact eq
    · have T : (V a)^2=V a := by rw [← map_pow,E,V.map_add_eq_of_lt_left (by simpa using gt)]
      rw [pow_two] at T
      exact mul_left_cancel₀ (ne_of_gt (zero_lt_one.trans gt)) (T.trans (mul_one _).symm)
  let aa : O := ⟨a,H.le⟩
  have poly : aa^2-aa-1=0 := Subtype.ext ha
  have poly' : (q aa)^2-q aa-1=0 := by
    simpa only [map_sub,map_pow,map_one,map_zero] using congrArg q poly
  have twozero : (2:ResidueField O)=0 := by
    rw [← map_ofNat q 2]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr
      ((Valuation.mem_maximalIdeal_iff L V).mpr h2lt)
  let I : (𝓞 K) ⧸ v.asIdeal ≃+* ResidueField O := ActualCompletion.globalResidueEquiv (K:=K) v
  have hc : Nat.card (ResidueField O)=4 := by
    rw [← Nat.card_congr I.toEquiv]
    calc
      Nat.card ((𝓞 K) ⧸ v.asIdeal) = 2^(v.asIdeal.inertiaDeg ℤ) :=
        (Ideal.pow_inertiaDeg 2 v.asIdeal).symm
      _ = 4 := by rw [hf]; decide
  have W (i j : Fin 2) (h : q x=q ((i.val:O)+j.val*aa)) :
      V ((x:L)-((i.val:L)+j.val*a)) < 1 := by
    have E := Ideal.Quotient.eq.mp h
    have B := (Valuation.mem_maximalIdeal_iff L V).mp E
    change V (O.subtype (x - ((i.val:O)+j.val*aa))) < 1 at B
    simpa only [map_sub,map_add,map_mul,map_natCast,ValuationSubring.subtype_apply,aa] using B
  rcases dyadic_four_residues hc twozero poly' (q x) with h|h|h|h
  · exact ⟨0,0,W 0 0 (by simpa using h)⟩
  · exact ⟨1,0,W 1 0 (by simpa using h)⟩
  · exact ⟨0,1,W 0 1 (by simpa using h)⟩
  · exact ⟨1,1,W 1 1 (by simpa [add_comm] using h)⟩

#print axioms StrongRudin.Numeric.dyadic_four_residues
#print axioms StrongRudin.Numeric.actual_dyadic_four_digits

end
end StrongRudin.Numeric
