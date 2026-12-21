import StrongRudin.DyadicActualRatioTower
import Mathlib.Topology.Algebra.Valued.ValuationTopology

namespace StrongRudin.Numeric
open Filter WithZero MonoidWithZeroHom.ValueGroup₀
open scoped Topology
noncomputable section

private theorem neg_log_nat {g : ℤᵐ⁰} (h : g < 1) (h0 : g ≠ 0) :
    ∃ n : ℕ, 0 < n ∧ g = exp (-(n:ℤ)) := by
  have hn : g.log < 0 := by
    simpa using (WithZero.log_lt_log h0 (by simp : (1:ℤᵐ⁰) ≠ 0)).mpr h
  let n := (-g.log).toNat
  have he : (n:ℤ) = -g.log := Int.toNat_of_nonneg (by omega)
  refine ⟨n,by omega,?_⟩
  rw [he,neg_neg,exp_log h0]

theorem discrete_valuation_powers_cofinal {g a : ℤᵐ⁰} (h : g < 1) (h0 : g ≠ 0) (ha : a ≠ 0) :
    ∃ n : ℕ, g^n < a := by
  obtain ⟨d,hd,hde⟩ := neg_log_nat h h0
  refine ⟨a.log.natAbs+1,?_⟩
  rw [hde,← exp_nsmul,Int.nsmul_eq_mul,← exp_log ha,exp_lt_exp]
  have ha' : -(a.log.natAbs:ℤ) ≤ a.log := by
    rw [Int.natCast_natAbs]
    exact neg_abs_le _
  have hp : (1:ℤ) ≤ d := by exact_mod_cast hd
  have hm := mul_le_mul_of_nonneg_left (show -(d:ℤ) ≤ -1 by omega)
    (show (0:ℤ) ≤ ((a.log.natAbs+1:ℕ):ℤ) by positivity)
  calc
    (((a.log.natAbs+1:ℕ):ℤ))*(-(d:ℤ)) ≤ (((a.log.natAbs+1:ℕ):ℤ))*(-1) := hm
    _ = -(a.log.natAbs:ℤ)-1 := by push_cast; ring
    _ < a.log := by omega

/-- The uniformizer value is chosen in the restricted value group of the actual
small field. No assumption that it attains the ambient value `exp (-1)`. -/
theorem largest_subunit_value {E : Type*} [Field E] (W : Valuation E ℤᵐ⁰)
    (h : ∃ x : E, W x < 1 ∧ W x ≠ 0) :
    ∃ π : E, W π < 1 ∧ W π ≠ 0 ∧ ∀ y : E, W y < 1 → W y ≤ W π := by
  classical
  let good (n : ℕ) : Prop := 0 < n ∧ ∃ x : E, W x = exp (-(n:ℤ))
  have eg : ∃ n, good n := by
    obtain ⟨x,hx,hx0⟩ := h
    obtain ⟨n,hn,he⟩ := neg_log_nat hx hx0
    exact ⟨n,hn,x,he⟩
  obtain ⟨hp,π,hπ⟩ := Nat.find_spec eg
  refine ⟨π,?_,by simp [hπ],?_⟩
  · rw [hπ,← exp_zero]
    exact exp_lt_exp.mpr (by omega)
  · intro y hy
    by_cases h0 : W y = 0
    · simp [h0]
    obtain ⟨m,hm,he⟩ := neg_log_nat hy h0
    have le : Nat.find eg ≤ m := Nat.find_min' eg ⟨hm,y,he⟩
    rw [hπ,he,exp_le_exp]
    omega

/-- The valuation on the chosen subfield induces precisely the inherited
topology, not an unrelated valuation/topology selected after completion. -/
@[instance_reducible]
def valued_subfield
    {E : Type*} [Field E] [Valued E ℤᵐ⁰] (S : Subfield E) (u : S)
    (hu : (Valued.v : Valuation E ℤᵐ⁰) u < 1)
    (hu₀ : (Valued.v : Valuation E ℤᵐ⁰) u ≠ 0) : Valued S ℤᵐ⁰ := by
  let W : Valuation E ℤᵐ⁰ := Valued.v
  let W' : Valuation S ℤᵐ⁰ := W.comap S.subtype
  refine
    { toUniformSpace := inferInstance
      toIsUniformAddGroup := S.toAddSubgroup.isUniformAddGroup
      v := W'
      is_topological_valuation := ?_ }
  intro s
  rw [show 𝓝 (0:S) = Filter.comap (fun x:S => (x:E)) (𝓝 (0:E)) from
    nhds_subtype_eq_comap, Filter.mem_comap]
  constructor
  · rintro ⟨U,hU,hUS⟩
    obtain ⟨γ,hγ⟩ := Valued.mem_nhds_zero.mp hU
    have nz : embedding γ.val ≠ 0 := fun hx =>
      γ.ne_zero (embedding_strictMono.injective (hx.trans (map_zero embedding).symm))
    obtain ⟨n,hn⟩ := discrete_valuation_powers_cofinal hu hu₀ nz
    have hp : W' (u^n) ≠ 0 := by
      rw [map_pow]
      exact pow_ne_zero _ hu₀
    let r := Units.mk0 (W'.restrict (u^n))
      (fun e => hp ((Valuation.restrict_eq_zero_iff _).mp e))
    refine ⟨r,?_⟩
    intro x hx
    apply hUS
    apply hγ
    apply (Valuation.restrict_lt_iff_lt_embedding W).mpr
    have H : W' x < W' (u^n) := (Valuation.restrict_lt_iff W').mp hx
    rw [map_pow] at H
    exact H.trans hn
  · rintro ⟨γ,hγ⟩
    obtain ⟨x,hx⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective (.ofClass W') γ.val
    have nz : W.restrict (x:E) ≠ 0 := by
      intro hz
      have h := (Valuation.restrict_eq_zero_iff W).mp hz
      have hm : W'.restrict x = 0 := (Valuation.restrict_eq_zero_iff W').mpr h
      exact γ.ne_zero (hx.symm.trans hm)
    let r := Units.mk0 (W.restrict (x:E)) nz
    refine ⟨{y:E | W.restrict y < r.val},Valued.mem_nhds_zero.mpr ⟨r,subset_rfl⟩,?_⟩
    intro y hy
    apply hγ
    change W'.restrict y < γ.val
    rw [← hx]
    apply (Valuation.restrict_lt_iff W').mpr
    exact (Valuation.restrict_lt_iff W).mp hy

/-- The same restriction of a field map induces a local homomorphism on its
valuation rings and hence the canonical map of residue fields. -/
def integerLocalMap
    {K E : Type*} [Field K] [Field E] (V : Valuation K ℤᵐ⁰) (W : Valuation E ℤᵐ⁰)
    (j : K →+* E) (e : ℕ) (hv : ∀ x, W (j x)=V x^e) :
    V.valuationSubring →+* W.valuationSubring :=
  RingHom.codRestrict (j.comp V.valuationSubring.toSubring.subtype)
    W.valuationSubring.toSubring (fun x => by
      change W (j x) ≤ 1
      rw [hv]
      exact pow_le_one₀ zero_le x.property)

theorem integerLocalMap_isLocal
    {K E : Type*} [Field K] [Field E] (V : Valuation K ℤᵐ⁰) (W : Valuation E ℤᵐ⁰)
    (j : K →+* E) (e : ℕ) (he : e ≠ 0) (hv : ∀ x, W (j x)=V x^e) :
    IsLocalHom (integerLocalMap V W j e hv) := by
  constructor
  intro x hx
  apply (Valuation.Integers.isUnit_iff_valuation_eq_one (Valuation.valuationSubring.integers V)).mpr
  have H := (Valuation.Integers.isUnit_iff_valuation_eq_one
    (Valuation.valuationSubring.integers W)).mp hx
  change W (j x) = 1 at H
  rw [hv] at H
  exact (pow_eq_one_iff_of_nonneg zero_le he).mp H

#print axioms StrongRudin.Numeric.largest_subunit_value
#print axioms StrongRudin.Numeric.valued_subfield
#print axioms StrongRudin.Numeric.integerLocalMap_isLocal

end
end StrongRudin.Numeric
