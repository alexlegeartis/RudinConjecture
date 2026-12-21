import StrongRudin.FixedPivotInducingEmbedding

namespace StrongRudin.FixedPivot
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum WithZero Filter Set
open scoped Topology NumberField
noncomputable section
namespace ActualCompletion
open MonoidWithZeroHom.ValueGroup₀

section Residue

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]
variable (v : HeightOneSpectrum R)

local notation "V" => v.adicCompletion K
local notation "O" => v.adicCompletionIntegers K
local notation "m" => IsLocalRing.maximalIdeal O

private theorem exists_dense_mem_nhds (x : V) {s : Set V} (hs : s ∈ 𝓝 x) :
    ∃ z : K, algebraMap K V z ∈ s := by
  rcases (mem_closure_iff_nhds.mp (v.denseRange_algebraMap K x)) s hs with ⟨_, hz, a, rfl⟩
  exact ⟨a,hz⟩

theorem completion_residue_approx (x : V) {r : ℤᵐ⁰} (hr : r ≠ 0) :
    ∃ z : K, Valued.v (x - algebraMap K V z) < r := by
  obtain ⟨y, hy⟩ := v.valuedAdicCompletion_surjective (K := K) r
  have hny : (Valued.v : Valuation V ℤᵐ⁰) y ≠ 0 := hy.trans_ne hr
  let g := Units.mk0 ((Valued.v : Valuation V ℤᵐ⁰).restrict y)
    (fun h => hny ((Valuation.restrict_eq_zero_iff _).mp h))
  have hball : { z : V | (Valued.v : Valuation V ℤᵐ⁰) z < r } ∈ 𝓝 (0 : V) := by
    apply (Valued.mem_nhds_zero).mpr
    refine ⟨g,fun a ha => ?_⟩
    rw [Set.mem_ofPred_eq] at ha
    change (Valued.v : Valuation V ℤᵐ⁰).restrict a <
      (Valued.v : Valuation V ℤᵐ⁰).restrict y at ha
    exact hy ▸ (Valuation.restrict_lt_iff _).mp ha
  have hcont : ContinuousAt (fun a : V => x - a) x := continuousAt_const.sub continuousAt_id
  have hn : {a : V | (Valued.v : Valuation V ℤᵐ⁰) (x - a) < r} ∈ 𝓝 x := by
    exact hcont.preimage_mem_nhds (by rw [sub_self]; exact hball)
  exact exists_dense_mem_nhds v x hn

private theorem completion_maximal_iff (a : O) :
    a ∈ m ↔ (Valued.v : Valuation V ℤᵐ⁰) a < 1 :=
  (Valued.v : Valuation V ℤᵐ⁰).mem_maximalIdeal_iff

theorem global_comap_completion_maximal :
    Ideal.comap (algebraMap R O) m = v.asIdeal := by
  ext r
  rw [Ideal.mem_comap, completion_maximal_iff, algebraMap_adicCompletionIntegers_apply,
    adicCompletion.valued_coe, valuation_lt_one_iff_mem]

def globalResidueHom : R ⧸ v.asIdeal →+* O ⧸ m :=
  Ideal.quotientMap _ (algebraMap R O) ((global_comap_completion_maximal (K := K) v).symm.le)

theorem globalResidueHom_surjective : Function.Surjective (globalResidueHom (K := K) v) := by
  intro z
  obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective z
  obtain ⟨y, hy⟩ := completion_residue_approx v (x : V) one_ne_zero
  have hy' : v.valuation K y ≤ 1 := by
    have h : (Valued.v : Valuation V ℤᵐ⁰) (algebraMap K V y) ≤ 1 := by
      have he : (algebraMap K V y) = (x : V) - ((x : V) - (algebraMap K V y)) := by abel
      rw [he,sub_eq_add_neg]
      refine ((Valued.v : Valuation V ℤᵐ⁰).map_add _ _).trans (max_le ?_ ?_)
      · exact (mem_adicCompletionIntegers R K v).mp x.2
      · exact ((Valued.v : Valuation V ℤᵐ⁰).map_neg _).trans_le hy.le
    change (Valued.v : Valuation V ℤᵐ⁰) (y : V) ≤ 1 at h
    rwa [adicCompletion.valued_coe] at h
  obtain ⟨a,b,hab⟩ := v.exists_primeCompl_mul_eq_of_integer y hy'
  let Y : O := ⟨algebraMap K V y, (mem_adicCompletionIntegers R K v).mpr
    (by change (Valued.v : Valuation V ℤᵐ⁰) (y : V) ≤ 1; rwa [adicCompletion.valued_coe])⟩
  have heq : Ideal.Quotient.mk m x = Ideal.Quotient.mk m Y :=
    Ideal.Quotient.eq.mpr ((completion_maximal_iff v (x-Y)).mpr hy)
  have hY : Y * algebraMap R O b = algebraMap R O a := by
    apply Subtype.ext
    change (algebraMap K V y) * (algebraMap K V (algebraMap R K b)) =
      algebraMap K V (algebraMap R K a)
    rw [← map_mul,hab]
  let : v.asIdeal.IsMaximal := v.isMaximal
  let : Field (R ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  let : Field (O ⧸ m) := Ideal.Quotient.field m
  have hb : Ideal.Quotient.mk v.asIdeal (b:R) ≠ 0 :=
    fun hb => b.2 (Ideal.Quotient.eq_zero_iff_mem.mp hb)
  refine ⟨Ideal.Quotient.mk v.asIdeal a / Ideal.Quotient.mk v.asIdeal (b:R),?_⟩
  have h1 := congrArg (Ideal.Quotient.mk m) hY
  rw [map_mul] at h1
  have h2 : globalResidueHom (K := K) v (Ideal.Quotient.mk v.asIdeal (b:R)) ≠ 0 := by
    exact (map_ne_zero_iff _ (globalResidueHom (K := K) v).injective).mpr hb
  rw [map_div₀,div_eq_iff h2,heq]
  exact h1.symm

def globalResidueEquiv : R ⧸ v.asIdeal ≃+* O ⧸ m := by
  letI : v.asIdeal.IsMaximal := v.isMaximal
  letI : Field (R ⧸ v.asIdeal) := Ideal.Quotient.field v.asIdeal
  exact RingEquiv.ofBijective (globalResidueHom v) ⟨(globalResidueHom v).injective,
    globalResidueHom_surjective v⟩

end Residue
section Tower

variable {A B K L : Type*} [CommRing A] [CommRing B] [IsDedekindDomain A]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B]
  [Field K] [Field L] [Algebra K L] [Algebra A K] [IsFractionRing A K]
  [Algebra A L] [IsScalarTower A K L]
  [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]

variable (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
  [w.asIdeal.LiesOver v.asIdeal]

local notation "V" => v.adicCompletion K
local notation "W" => w.adicCompletion L
local notation "Ov" => v.adicCompletionIntegers K
local notation "Ow" => w.adicCompletionIntegers L
local notation "mv" => IsLocalRing.maximalIdeal Ov
local notation "mw" => IsLocalRing.maximalIdeal Ow
local notation "e" => v.asIdeal.ramificationIdx' w.asIdeal

theorem completedMap_valued (x : V) :
    (Valued.v : Valuation W ℤᵐ⁰) (completedMap v w x) =
      (Valued.v : Valuation V ℤᵐ⁰) x ^ e := by
  let : w.asIdeal.IsPrime := w.isPrime
  have hep : e ≠ 0 := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ v.ne_bot
  by_cases hx : x = 0
  · simp [hx,zero_pow hep]
  have hwx : completedMap (K := K) (L := L) v w x ≠ 0 :=
    (map_ne_zero_iff _ (completedMap (K := K) (L := L) v w).injective).mpr hx
  have hV := Valued.locally_const
    ((Valuation.ne_zero_iff (Valued.v : Valuation V ℤᵐ⁰)).2 hx)
  have hW := Valued.locally_const
    ((Valuation.ne_zero_iff (Valued.v : Valuation W ℤᵐ⁰)).2 hwx)
  have hpre := (completedMap_continuous (K := K) (L := L) v w).continuousAt.preimage_mem_nhds hW
  obtain ⟨a, ha⟩ := exists_dense_mem_nhds v x (inter_mem hV hpre)
  have hva : (Valued.v : Valuation V ℤᵐ⁰) (algebraMap K V a) = Valued.v x := ha.1
  have hwa : (Valued.v : Valuation W ℤᵐ⁰) (completedMap v w (algebraMap K V a)) =
    Valued.v (completedMap v w x) := ha.2
  rw [← hva, ← hwa, completedMap_algebraMap]
  change Valued.v (algebraMap K L a : W) = (Valued.v (a : V)) ^ e
  rw [adicCompletion.valued_coe, adicCompletion.valued_coe]
  exact (HeightOneSpectrum.valuation_liesOver L v w a).symm

def completedIntegerMap : Ov →+* Ow :=
  RingHom.codRestrict ((completedMap v w).comp (v.adicCompletionIntegers K).subtype)
    (w.adicCompletionIntegers L).toSubring (by
      intro x
      change _ ∈ w.adicCompletionIntegers L
      rw [mem_adicCompletionIntegers, RingHom.comp_apply]
      change Valued.v (completedMap v w (x : V)) ≤ 1
      rw [completedMap_valued]
      simpa using pow_le_pow_left' ((mem_adicCompletionIntegers A K v).mp x.2) e)

theorem completed_comap_maximal :
    Ideal.comap (completedIntegerMap (K := K) (L := L) v w) mw = mv := by
  let : w.asIdeal.IsPrime := w.isPrime
  have hep : e ≠ 0 := Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ v.ne_bot
  ext x
  rw [Ideal.mem_comap, completion_maximal_iff, completion_maximal_iff]
  change (Valued.v : Valuation W ℤᵐ⁰) (completedMap v w (x : V)) < 1 ↔ _
  rw [completedMap_valued]
  simpa using pow_lt_pow_iff_left₀ (a := (Valued.v : Valuation V ℤᵐ⁰) x) (b := (1 : ℤᵐ⁰)) zero_le zero_le hep

theorem completedIntegerMap_algebraMap (a : A) :
    completedIntegerMap v w (algebraMap A Ov a) = algebraMap B Ow (algebraMap A B a) := by
  apply Subtype.ext
  simp only [algebraMap_adicCompletionIntegers_apply]
  change completedMap v w (algebraMap K V (algebraMap A K a)) =
    algebraMap L W (algebraMap B L (algebraMap A B a))
  rw [completedMap_algebraMap]
  congr 1
  rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

theorem completed_inertiaDeg :
    letI : Algebra Ov Ow := (completedIntegerMap (K := K) (L := L) v w).toAlgebra
    Ideal.inertiaDeg mw ↥Ov = w.asIdeal.inertiaDeg A := by
  let : Algebra Ov Ow := (completedIntegerMap (K := K) (L := L) v w).toAlgebra
  let : Ideal.LiesOver mw mv := ⟨(completed_comap_maximal v w).symm⟩
  let : v.asIdeal.IsMaximal := v.isMaximal
  let : w.asIdeal.IsMaximal := w.isMaximal
  rw [Ideal.inertiaDeg_eq_of_isMaximal mv mw, Ideal.inertiaDeg_eq_of_isMaximal v.asIdeal w.asIdeal]
  symm
  apply Algebra.finrank_eq_of_equiv_equiv (globalResidueEquiv (K := K) v)
    (globalResidueEquiv (K := L) w)
  apply RingHom.ext
  intro x
  obtain ⟨a,rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe]
  change Ideal.Quotient.mk mw (completedIntegerMap v w (algebraMap A Ov a)) =
    Ideal.Quotient.mk mw (algebraMap B Ow (algebraMap A B a))
  rw [completedIntegerMap_algebraMap]

theorem completed_maximal_map :
    Ideal.map (completedIntegerMap (K := K) (L := L) v w) mv = mw ^ e := by
  let t : Valuation V ℤᵐ⁰ := Valued.v
  let u : Valuation W ℤᵐ⁰ := Valued.v
  obtain ⟨a,ha⟩ : ∃ a : Ov, t.IsUniformizer (a:V) :=
    Valuation.exists_isUniformizer_of_isCyclic_of_nontrivial t
  obtain ⟨b,hb⟩ : ∃ b : Ow, u.IsUniformizer (b:W) :=
    Valuation.exists_isUniformizer_of_isCyclic_of_nontrivial u
  have htu : t a = u b := by
    rw [ha.val, hb.val]
    rw [Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (v.valuedAdicCompletion_surjective (K := K)),
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
      (w.valuedAdicCompletion_surjective (K := L))]
  have hval : u (completedMap v w (a : V)) = u (b ^ e : ↥Ow) := by
    rw [completedMap_valued]
    change t a ^ e = u ((b:W)^e)
    rw [map_pow,htu]
  have hav : mv = Ideal.span {a} := ha.is_generator
  have hbw : mw = Ideal.span {b} := hb.is_generator
  rw [hav, Ideal.map_span, Set.image_singleton, hbw, Ideal.span_singleton_pow]
  apply le_antisymm <;> rw [Ideal.span_singleton_le_span_singleton]
  · exact ((adicCompletionIntegers.integers (K := L) w).dvd_iff_le).mpr hval.le
  · exact ((adicCompletionIntegers.integers (K := L) w).dvd_iff_le).mpr hval.ge

theorem completed_ramificationIdx :
    letI : Algebra Ov Ow := (completedIntegerMap (K := K) (L := L) v w).toAlgebra
    Ideal.ramificationIdx mw ↥Ov = w.asIdeal.ramificationIdx A := by
  let : Algebra Ov Ow := (completedIntegerMap (K := K) (L := L) v w).toAlgebra
  let : Ideal.LiesOver mw mv := ⟨(completed_comap_maximal v w).symm⟩
  let : w.asIdeal.IsPrime := w.isPrime
  let : Algebra (Localization.AtPrime mv) (Localization.AtPrime mw) :=
    Localization.AtPrime.algebraOfLiesOver mv mw
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot,
    Ideal.ramificationIdx_eq mv mw]
  have heq : Ideal.map (algebraMap Ov (Localization.AtPrime mw)) mv =
      (IsLocalRing.maximalIdeal (Localization.AtPrime mw)) ^ e := by
    rw [IsScalarTower.algebraMap_eq Ov Ow (Localization.AtPrime mw), ← Ideal.map_map]
    change Ideal.map (algebraMap Ow (Localization.AtPrime mw)) (Ideal.map (completedIntegerMap v w) mv) = _
    rw [completed_maximal_map, Ideal.map_pow, Localization.AtPrime.map_eq_maximalIdeal]
  have hmw : mw ≠ ⊥ := by
    obtain ⟨b, hb⟩ : ∃ b : Ow, (Valued.v : Valuation W ℤᵐ⁰).IsUniformizer (b:W) :=
      Valuation.exists_isUniformizer_of_isCyclic_of_nontrivial (Valued.v : Valuation W ℤᵐ⁰)
    have hmem : b ∈ mw := (completion_maximal_iff w b).mpr hb.val_lt_one
    intro h
    rw [h, Ideal.mem_bot] at hmem
    exact hb.ne_zero (congrArg Subtype.val hmem)
  have hdvr := IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain Ow hmw
    (Localization.AtPrime mw)
  rw [heq, hdvr.length_quotient_pow_maximalIdeal, ENat.toNat_natCast]

end Tower

section Degree

open scoped Valued
open scoped StrongRudin.FixedPivot.ActualCompletion

variable {A B K L : Type*} [CommRing A] [CommRing B] [IsDedekindDomain A]
  [IsDedekindDomain B] [Algebra A B] [Module.IsTorsionFree A B]
  [Field K] [Field L] [Algebra K L] [Algebra A K] [IsFractionRing A K]
  [Algebra A L] [IsScalarTower A K L]
  [Algebra B L] [IsFractionRing B L] [IsScalarTower A B L]
variable (v : HeightOneSpectrum A) (w : HeightOneSpectrum B)
  [w.asIdeal.LiesOver v.asIdeal]

local notation "V" => v.adicCompletion K
local notation "W" => w.adicCompletion L
local notation "Ov" => v.adicCompletionIntegers K
local notation "Ow" => w.adicCompletionIntegers L
local notation "mv" => IsLocalRing.maximalIdeal Ov
local notation "mw" => IsLocalRing.maximalIdeal Ow
local notation "e" => v.asIdeal.ramificationIdx' w.asIdeal

variable [FiniteDimensional (v.adicCompletion K) (w.adicCompletion L)]

local instance rankOneBaseCompletion : (Valued.v : Valuation V ℤᵐ⁰).RankOne :=
  Valuation.IsRankOneDiscrete.rankOne (Valued.v : Valuation V ℤᵐ⁰)
    (by norm_num : (1 : NNReal) < 2)

local instance integerAlgebra : Algebra Ov Ow := (completedIntegerMap (K := K) (L := L) v w).toAlgebra
local instance integerExtensionAlgebra : Algebra Ov W := (algebraMap V W).comp
  (algebraMap Ov V) |>.toAlgebra
local instance integerCompletionTower : IsScalarTower Ov V W :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl
local instance integerExtensionTower : IsScalarTower Ov Ow W :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

set_option maxHeartbeats 800000 in
/-- The upper ring of integers is a finite module over the lower one:
a single scalar sends every coordinate of its elements into the base
ring of integers. Thus it embeds into a finite free module over a DVR. -/
theorem completedInteger_finite : Module.Finite Ov Ow := by
  let : w.asIdeal.IsPrime := w.isPrime
  have hep : 1 ≤ e :=
    Nat.pos_of_ne_zero (Ideal.IsDedekindDomain.ramificationIdx'_ne_zero_of_liesOver _ v.ne_bot)
  let b := Module.finBasis V W
  let I := Fin (Module.finrank V W)
  let U : Set W := { x | ∀ i : I, (Valued.v : Valuation V ℤᵐ⁰) (b.equivFun x i) ≤ 1 }
  have hvBall : { x : V | (Valued.v : Valuation V ℤᵐ⁰) x ≤ 1 } ∈ 𝓝 (0 : V) := by
    refine Valued.mem_nhds_zero.mpr ⟨1, fun x hx => ?_⟩
    exact (Valuation.restrict_lt_iff_lt_embedding _).mp hx |>.le.trans (by simp)
  have hU : U ∈ 𝓝 (0 : W) := by
    have hset : U = ⋂ i : I, { x : W | (Valued.v : Valuation V ℤᵐ⁰) (b.equivFun x i) ≤ 1 } := by
      ext x
      simp [U]
    rw [hset,Filter.iInter_mem]
    intro i
    let ev : W →ₗ[V] V :=
      (LinearMap.proj i : (I → V) →ₗ[V] V).comp b.equivFun.toLinearMap
    have hev : Continuous (ev : W → V) := LinearMap.continuous_of_finiteDimensional ev
    have hcont : Continuous (fun x : W => b.equivFun x i) := by simpa [ev,Function.comp_def,Function.eval] using hev
    exact (hcont.continuousAt (x := (0:W))).preimage_mem_nhds
      (t := {x : V | (Valued.v : Valuation V ℤᵐ⁰) x ≤ 1}) (by simpa using hvBall)
  obtain ⟨g,hg⟩ := Valued.mem_nhds_zero.mp hU
  let r : ℤᵐ⁰ := embedding g.val
  have hr : r ≠ 0 := by
    intro hz
    exact g.ne_zero (embedding_strictMono.injective (hz.trans (map_zero embedding).symm))
  obtain ⟨d,hd⟩ := Valuation.exists_isUniformizer_of_isCyclic_of_nontrivial
    (Valued.v : Valuation V ℤᵐ⁰)
  let s : ℤᵐ⁰ := min r 1 * (Valued.v : Valuation V ℤᵐ⁰) d
  have hmin : 0 < min r 1 := lt_min (zero_lt_iff.mpr hr) zero_lt_one
  have hs : s < min r 1 := by
    simpa [s] using mul_lt_mul_of_pos_left hd.val_lt_one hmin
  have hsp : s ≠ 0 := mul_ne_zero hmin.ne' hd.val_ne_zero
  obtain ⟨c,hc⟩ := v.valuedAdicCompletion_surjective (K := K) s
  have hcn : c ≠ 0 := by
    intro hc0
    simp [hc0,hsp.symm] at hc
  have hcB : (Valued.v : Valuation W ℤᵐ⁰) (algebraMap V W c) < r := by
    change Valued.v (completedMap v w c) < r
    rw [completedMap_valued, hc]
    have hstep : s ^ e ≤ s := pow_le_of_le_one zero_le (hs.le.trans (min_le_right r 1)) (Nat.ne_of_gt hep)
    exact hstep.trans_lt (hs.trans_le (min_le_left r 1))
  let φ : W →ₗ[V] (I → V) := b.equivFun.toLinearMap.comp (LinearMap.lsmul V W c)
  have hφ (x : Ow) (i : I) : φ (x : W) i ∈ v.adicCompletionIntegers K := by
    have hx : (Valued.v : Valuation W ℤᵐ⁰) (c • (x : W)) < r := by
      rw [Algebra.smul_def,map_mul]
      refine (mul_le_of_le_one_right' ((mem_adicCompletionIntegers B L w).mp x.2)).trans_lt hcB
    have hx' : (Valued.v : Valuation W ℤᵐ⁰).restrict (c • (x : W)) < g.val :=
      (Valuation.restrict_lt_iff_lt_embedding _).mpr hx
    exact (mem_adicCompletionIntegers A K v).mpr ((hg hx') i)
  let ψ : Ow →ₗ[Ov] (I → Ov) :=
    { toFun := fun x i => ⟨φ (x : W) i,hφ x i⟩
      map_add' := fun x y => by funext i; apply Subtype.ext; exact congrFun (φ.map_add (x:W) (y:W)) i
      map_smul' := fun a x => by
        funext i
        apply Subtype.ext
        exact congrFun (φ.map_smul (a:V) (x:W)) i }
  apply Module.Finite.of_injective ψ
  intro x y H
  have He : φ (x : W) = φ (y : W) := by
    funext i
    exact congrArg (fun f : I → Ov => ((f i : Ov) : V)) H
  apply Subtype.ext
  have HH := b.equivFun.injective He
  change c • (x : W) = c • (y : W) at HH
  rw [Algebra.smul_def,Algebra.smul_def] at HH
  exact mul_left_cancel₀ ((map_ne_zero_iff _ (algebraMap V W).injective).mpr hcn) HH

set_option maxHeartbeats 450000 in
/-- The degree of the actual extension at height-one places is the
product of its original relative ramification index and inertia degree. -/
theorem completed_finrank_eq_ef :
    Module.finrank V W = w.asIdeal.ramificationIdx A * w.asIdeal.inertiaDeg A := by
  classical
  let : Module.Finite Ov Ow := completedInteger_finite v w
  let : Module.IsTorsionFree Ov Ow := .of_smul_eq_zero fun a x h => by
    rw [Algebra.smul_def, mul_eq_zero] at h
    exact h.imp (fun H => by
      have H' : completedMap (K := K) (L := L) v w (a:V) = 0 :=
        congrArg (fun z : Ow => (z : W)) H
      have H0 : completedMap (K := K) (L := L) v w (0:V) = 0 := map_zero _
      have ha : (a:V) = 0 := (completedMap (K := K) (L := L) v w).injective (H'.trans H0.symm)
      exact Subtype.ext ha) id
  let : Module.Free Ov Ow := Module.free_of_finite_type_torsion_free'
  let : Module.Flat Ov Ow := Module.Flat.of_free
  let : Ideal.LiesOver mw mv := ⟨(completed_comap_maximal v w).symm⟩
  let q : Ideal.primesOver mv ↥Ow := ⟨mw, inferInstance, inferInstance⟩
  let : Subsingleton (Ideal.primesOver mv ↥Ow) := ⟨fun p₁ p₂ => by
    apply Subtype.ext
    have hp₁ : p₁.1.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal p₁.1 mv
    have hp₂ : p₂.1.IsMaximal := Ideal.IsMaximal.of_liesOver_isMaximal p₂.1 mv
    exact (hp₁.eq_of_le (IsLocalRing.maximalIdeal.isMaximal _).ne_top
      (IsLocalRing.le_maximalIdeal hp₁.ne_top)).trans
      (hp₂.eq_of_le (IsLocalRing.maximalIdeal.isMaximal _).ne_top
        (IsLocalRing.le_maximalIdeal hp₂.ne_top)).symm⟩
  let : Fintype (Ideal.primesOver mv ↥Ow) := Fintype.ofSubsingleton q
  have h := Ideal.sum_ramification_inertia_eq_finrank mv Ow
  rw [Finset.sum_eq_single q (by
    intro b _ hne
    exact False.elim (hne (Subsingleton.elim b q))) (by simp)] at h
  rw [IsFractionRing.finrank_eq Ov V Ow W, ← h]
  change Ideal.ramificationIdx mw ↥Ov * Ideal.inertiaDeg mw ↥Ov = _
  rw [completed_ramificationIdx, completed_inertiaDeg]

end Degree
end ActualCompletion
end
end StrongRudin.FixedPivot

#print axioms StrongRudin.FixedPivot.ActualCompletion.globalResidueEquiv
#print axioms StrongRudin.FixedPivot.ActualCompletion.completed_inertiaDeg
#print axioms StrongRudin.FixedPivot.ActualCompletion.completed_ramificationIdx
#print axioms StrongRudin.FixedPivot.ActualCompletion.completedInteger_finite
#print axioms StrongRudin.FixedPivot.ActualCompletion.completed_finrank_eq_ef
