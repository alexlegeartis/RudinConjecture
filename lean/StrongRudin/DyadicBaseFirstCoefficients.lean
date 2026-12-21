import StrongRudin.LocalJetBoundedIntegers
import StrongRudin.DyadicBaseIntegralPowers

namespace StrongRudin.FixedPivot.FontaineSource
open FontaineBridge SpectralPaper
open scoped NumberField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
local notation "P[" v "]" => NumberFieldWeights.p v
local instance baseFirstPrime (v : V F) : Fact P[v].Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local instance baseFirstNonunit (v : V F) : Fact (¬ IsUnit (P[v] : 𝓞_ℂ_[P[v]])) :=
  ⟨cpInt_prime_nonunit P[v]⟩

variable {v : V F} {E : Type*} [Field E] [Algebra ℚ_[P[v]] E]
variable (J : LocalJet v E)

private def LocalJet.representativeWith (t : E) (δ : CpAt v) (x : E) : CpAt v := by
  classical
  exact if x=t then δ else
    if h : ‖J.emb x‖≤1 then (J.first_exists x h).choose else 0

private theorem LocalJet.representativeWith_spec {t : E} {δ : CpAt v}
    (h : J.IsFirst t δ) (x : E) (hx : ‖J.emb x‖≤1) :
    J.IsFirst x (J.representativeWith t δ x) := by
  by_cases e : x=t
  · subst x; simpa [LocalJet.representativeWith] using h
  · simpa [LocalJet.representativeWith,e,hx] using (J.first_exists x hx).choose_spec

private theorem norm_two_of_dyadic (hp : P[v]=2) : ‖(2:CpAt v)‖=1/2 := by
  have E : (2:CpAt v)=(P[v]:CpAt v) :=
    (congrArg (fun n : ℕ => (n:CpAt v)) hp).symm
  rw [E,PadicComplex.norm_eq_norm P[v],Valuation.norm_def,
    PadicComplex.RankOne.hom_eq_embedding,Valuation.embedding_restrict,PadicComplex.valuation_p]
  have H : (P[v]:ℝ)=2 := by exact_mod_cast hp
  simp [H]

/-- The cyclotomic generator has first-coefficient norm at most four:
its fourth power is an integral scalar and the derivative coefficient
of the fourth-power relation has norm exactly one quarter. -/
theorem LocalJet.dyadic_zeta_mem_bounded (hp : P[v]=2) {ζ : E} (hz : ζ^4= -1)
    (hunit : ‖J.emb ζ‖=1) :
    ζ ∈ J.boundedIntegers 4 (by norm_num) := by
  refine ⟨hunit.le,?_⟩
  intro δ hd
  let D := J.representativeWith ζ δ
  have JD := J.representativeWith_spec hd
  have Dζ : D ζ = δ := by simp [D,LocalJet.representativeWith]
  have hA : ‖J.emb (ζ^4)‖≤1 := by rw [map_pow,norm_pow,hunit,one_pow]
  have H := J.first_pow_integral_defect D JD hunit.le 4
  simp only [Nat.reduceSub,Nat.cast_ofNat,Dζ] at H
  have Q : ‖D (ζ^4)‖≤1 := by
    have W := JD (ζ^4) hA
    rw [hz] at W ⊢
    exact J.first_padicInt_integral (-1:ℤ_[P[v]]) (by simpa only [map_neg,map_one] using W)
  let d := (4:CpAt v)*J.emb ζ^3*δ
  have Bd : ‖d‖≤1 := by
    have Z := IsUltrametricDist.norm_add_le_max (D (ζ^4)) (-(D (ζ^4)-d))
    rw [norm_neg,show D (ζ^4)+ -(D (ζ^4)-d)=d by ring] at Z
    exact Z.trans (max_le Q H)
  have h4 : ‖(4:CpAt v)‖=1/4 := by
    rw [show (4:CpAt v)=(2:CpAt v)^2 by norm_num,norm_pow,norm_two_of_dyadic hp]
    norm_num
  change ‖(4:CpAt v)*J.emb ζ^3*δ‖≤1 at Bd
  rw [norm_mul,norm_mul,norm_pow,hunit,one_pow,mul_one,h4] at Bd
  linarith only [Bd]

/-- The integral quadratic generator has integral first coefficient.
Its defining polynomial's derivative is a dyadic unit. -/
theorem LocalJet.dyadic_alpha_first_integral {α : E} (ha : α^2-α-1=0)
    (hu : ‖J.emb α‖=1) (hv : ‖2*J.emb α-1‖=1) {δ : CpAt v} (hd : J.IsFirst α δ) :
    ‖δ‖≤1 := by
  let D := J.representativeWith α δ
  have JD := J.representativeWith_spec hd
  have Dα : D α=δ := by simp [D,LocalJet.representativeWith]
  have A : α^2=α+1 := by linear_combination ha
  have hA : ‖J.emb (α+1)‖≤1 := by rw [← A,map_pow,norm_pow,hu,one_pow]
  have H := J.first_pow_integral_defect D JD hu.le 2
  simp only [Nat.reduceSub,Nat.cast_ofNat,pow_one,Dα,A] at H
  have J1 := JD 1 (by simp)
  have B := J.first_add_integral_defect (JD _ hu.le) J1 (JD _ hA)
  change ‖D (α+1)-D α-D 1‖≤1 at B
  rw [Dα] at B
  have W : ‖D 1‖≤1 := J.first_padicInt_integral 1 (by simpa only [map_one] using J1)
  let z := (2*J.emb α-1)*δ
  have eq : z = (D (α+1)-δ-D 1) + D 1 - (D (α+1)-2*J.emb α*δ) := by dsimp [z]; ring
  have C : ‖D (α+1)-δ-D 1 + D 1‖≤1 :=
    (IsUltrametricDist.norm_add_le_max _ _).trans (max_le B W)
  have Z : ‖z‖≤1 := by
    rw [eq,sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le C (by rw [norm_neg]; exact H))
  rw [show ‖z‖=‖δ‖ by dsimp [z]; rw [norm_mul,hv,one_mul]] at Z
  exact Z


/-- An integral base expansion controls every literal first coefficient
by four, i.e. normalized dyadic order at least minus two. -/
theorem LocalJet.dyadic_base_mem_bounded (hp : P[v]=2) {ζ α t : E}
    (hz : ζ^4= -1) (ha : α^2-α-1=0)
    (hζ : ‖J.emb ζ‖=1) (hα : ‖J.emb α‖=1) (hα' : ‖2*J.emb α-1‖=1)
    (hform : ∃ c : Fin 4 × Fin 2 → E, (∀ ij, c ij∈J.boundedIntegers 4 (by norm_num)) ∧
      t=∑ ij, c ij*(ζ-1)^ij.1.val*α^ij.2.val) :
    t∈J.boundedIntegers 4 (by norm_num) := by
  let S := J.boundedIntegers 4 (by norm_num)
  have Z : ζ∈S := J.dyadic_zeta_mem_bounded hp hz hζ
  have αS : α∈S := ⟨hα.le,fun _ d => (J.dyadic_alpha_first_integral ha hα hα' d).trans (by norm_num)⟩
  have N : (-1:E)∈S := by
    simpa only [map_neg,map_one] using J.padicInt_mem_bounded 4 (by norm_num) (-1:ℤ_[P[v]])
  have πS : ζ-1∈S := by
    rw [sub_eq_add_neg]
    exact S.add_mem Z N
  obtain ⟨c,hc,rfl⟩ := hform
  apply S.sum_mem
  intro ij _
  exact S.mul_mem (S.mul_mem (hc ij) (S.pow_mem πS _)) (S.pow_mem αS _)


section ActualBase
open IsDedekindDomain WithZero StrongRudin.Numeric

variable {K : Type*} [Field K] [NumberField K]
variable (w : HeightOneSpectrum (𝓞 K)) [w.asIdeal.LiesOver dyadicPrime]
local notation "L" => w.adicCompletion K

/-- On the exact dyadic base completion, integral generation and the
local jet bound give the required norm bound. The scalar-compatibility
argument belongs to the actual embedding and is explicit here. -/
theorem actual_dyadic_base_first_bound [Algebra ℚ_[P[v]] L] (J₀ : LocalJet v L)
    (hp : P[v]=2) (hf : w.asIdeal.inertiaDeg ℤ=2)
    (hbase : (Valued.v : Valuation L ℤᵐ⁰) 2=exp (-4:ℤ))
    (hlog : ∀ {x : L}, x≠0 → -Real.log ‖J₀.emb x‖ =
      -((((Valued.v : Valuation L ℤᵐ⁰) x).log:ℤ):ℝ)/4 * Real.log 2)
    (hcoeff : ∀ c : ℤ_[2], dyadicPadicEmbedding w c ∈ J₀.boundedIntegers 4 (by norm_num))
    {ζ α : L} (hz : ζ^4= -1) (ha : α^2-α-1=0) (x : w.adicCompletionIntegers K)
    {δ : CpAt v} (d : J₀.IsFirst (x:L) δ) : ‖δ‖≤4 := by
  let : CharZero L := (RingHom.charZero_iff (algebraMap K L).injective).mp inferInstance
  let V : Valuation L ℤᵐ⁰ := Valued.v
  have gen := dyadic_base_generator_values V hbase hz ha
  have unit {t : L} (ht : V t=1) : ‖J₀.emb t‖=1 := by
    have h0 : t≠0 := (V.ne_zero_iff).mp (by rw [ht]; exact one_ne_zero)
    have H := hlog h0
    change -Real.log ‖J₀.emb t‖ = -((V t).log:ℝ)/4 * Real.log 2 at H
    rw [ht,log_one] at H
    have G : Real.log ‖J₀.emb t‖=0 := by linarith
    have pos : 0<‖J₀.emb t‖ := norm_pos_iff.mpr ((map_ne_zero J₀.emb).mpr h0)
    rw [← Real.exp_log pos,G,Real.exp_zero]
  have uζ := unit gen.1
  have uα := unit gen.2.2.1
  have uα' := unit gen.2.2.2
  rw [map_sub,map_mul,map_ofNat,map_one] at uα'
  obtain ⟨c,hc⟩ := actual_dyadic_base_integral_powers w hf hbase hz ha x
  have M := J₀.dyadic_base_mem_bounded hp hz ha uζ uα uα'
    ⟨fun ij => dyadicPadicEmbedding w (c ij),fun ij => hcoeff (c ij),hc⟩
  exact M.2 δ d

end ActualBase

end
end StrongRudin.FixedPivot.FontaineSource

#print axioms StrongRudin.FixedPivot.FontaineSource.LocalJet.dyadic_zeta_mem_bounded
#print axioms StrongRudin.FixedPivot.FontaineSource.LocalJet.dyadic_alpha_first_integral

#print axioms StrongRudin.FixedPivot.FontaineSource.LocalJet.dyadic_base_mem_bounded

#print axioms StrongRudin.FixedPivot.FontaineSource.actual_dyadic_base_first_bound
