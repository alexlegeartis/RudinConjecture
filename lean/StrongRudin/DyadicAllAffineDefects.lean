import StrongRudin.DyadicUnramifiedFirstCoefficients
import StrongRudin.DyadicPointwiseAffineAssembly

namespace StrongRudin.FixedPivot.FontaineSource
open FontaineBridge SpectralPaper
open scoped NumberField StrongRudin.FixedPivot.ActualCompletion
noncomputable section
variable {F : Type*} [Field F] [NumberField F]
local notation "P[" v "]" => NumberFieldWeights.p v
local instance allAffinePrime (v : V F) : Fact P[v].Prime := ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local instance allAffineNonunit (v : V F) : Fact (¬ IsUnit (P[v] : 𝓞_ℂ_[P[v]])) :=
  ⟨cpInt_prime_nonunit P[v]⟩
variable {v : V F} {E : Type*} [Field E] [Algebra ℚ_[P[v]] E]

private theorem ultrametric_one {a b : CpAt v} (ha : ‖a‖≤1) (hb : ‖b‖≤1) : ‖a+b‖≤1 :=
  (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ha hb)

private theorem product_one {a b : CpAt v} (ha : ‖a‖≤1) (hb : ‖b‖≤1) : ‖a*b‖≤1 := by
  rw [norm_mul]
  exact mul_le_one₀ ha (norm_nonneg _) hb

theorem LocalJet.first_fraction_error (J : LocalJet v E)
    {a b s : E} {da db ds A B : CpAt v}
    (ha : J.IsFirst a da) (hb : J.IsFirst b db) (hs : J.IsFirst s ds)
    (eqn : b*s=a) (hia : ‖J.emb a‖≤1) (hib : ‖J.emb b‖≤1)
    (hae : ‖da-A‖≤1) (hbe : ‖db-B‖≤1) :
    ‖(J.emb b)^2*ds-(J.emb b*A-J.emb a*B)‖≤1 := by
  have e1 : J.emb b * J.emb s = J.emb a :=
    (J.emb.map_mul b s).symm.trans (congrArg J.emb eqn)
  have prod := J.first_mul_integral_defect hb hs (eqn ▸ ha)
  have eq : (J.emb b)^2*ds-(J.emb b*A-J.emb a*B) =
      J.emb b*(da-A)-J.emb a*(db-B)-J.emb b*(da-J.emb b*ds-J.emb s*db) := by
    linear_combination -db*e1
  rw [eq,sub_eq_add_neg,sub_eq_add_neg]
  exact ultrametric_one (v:=v)
    (ultrametric_one (v:=v) (product_one (v:=v) hib hae)
      (by simpa only [norm_neg] using product_one (v:=v) hia hbe))
    (by simpa only [norm_neg] using product_one (v:=v) hib prod)

theorem LocalJet.first_complement_error (J : LocalJet v E)
    {a b : E} {da db dc A B : CpAt v}
    (ha : J.IsFirst a da) (hb : J.IsFirst b db) (hc : J.IsFirst (b-a) dc)
    (hae : ‖da-A‖≤1) (hbe : ‖db-B‖≤1) :
    ‖dc-(B-A)‖ ≤ 1 := by
  have sum := J.first_add_integral_defect ha hc
    (show J.IsFirst (a+(b-a)) db by simpa only [add_sub_cancel] using hb)
  have eq : dc-(B-A) = (db-B)+ -(da-A)+ -(db-da-dc) := by ring
  rw [eq]
  exact ultrametric_one (v:=v)
    (ultrametric_one (v:=v) hbe (by simpa only [norm_neg] using hae))
    (by simpa only [norm_neg] using sum)

theorem LocalJet.dyadic_three_chart_defect (J : LocalJet v E)
    (hp : ActualCompletion.prime v = 2)
    {t s : E} {dt ds den : CpAt v}
    (ht : ‖J.emb t‖≤1) (hdt : J.IsFirst t dt) (hds : J.IsFirst s ds)
    (shape : let z := J.emb t
      let a := 2*(z^2+1)
      let b := (z+1)^2
      let c := J.emb s
      (den=b ∧ c=a/b) ∨ (den=a ∧ c=b/a) ∨ (den=b ∧ c=(b-a)/b))
    (hden : den≠0) :
    ‖den^2*ds-4*((J.emb t)^2-1)*dt‖≤1 ∨
      ‖den^2*ds+4*((J.emb t)^2-1)*dt‖≤1 := by
  let te := J.emb t
  let a : E := 2*(t^2+1)
  let b : E := (t+1)^2
  have ma : J.emb a = 2*(te^2+1) := by simp [a,te,map_ofNat]
  have mb : J.emb b = (te+1)^2 := by simp [b,te]
  have twoSq : ‖(2:CpAt v)‖^2 = (1/4:ℝ) := by
    rw [← norm_pow,show (2:CpAt v)^2=4 by norm_num,
      Numeric.Concrete.actual_dyadic_four_norm v hp]
  have two : ‖(2:CpAt v)‖ ≤ 1 := by
    nlinarith only [twoSq,sq_nonneg (‖(2:CpAt v)‖-1)]
  have ht2 : ‖te^2‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) ht
  have hia : ‖J.emb a‖ ≤ 1 := by
    rw [ma]
    exact product_one (v:=v) two (ultrametric_one (v:=v) ht2 (by simp))
  have hib : ‖J.emb b‖ ≤ 1 := by
    rw [mb,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (ultrametric_one (v:=v) ht (by simp))
  obtain ⟨da,ha⟩ := J.first_exists a hia
  obtain ⟨db,hb⟩ := J.first_exists b hib
  have hc (m : ℤ) : algebraMap ℤ E m ∈ J.boundedIntegers 1 le_rfl := by
    change (m:E) ∈ J.boundedIntegers 1 le_rfl
    simpa only [map_intCast] using J.padicInt_mem_bounded 1 le_rfl (m:ℤ_[P[v]])
  obtain ⟨hAe,hBe⟩ := J.first_quadratic_chart_errors ht hdt hc ha hb
  have good : (den=J.emb b ∧ J.emb s=J.emb a/J.emb b) ∨
      (den=J.emb a ∧ J.emb s=J.emb b/J.emb a) ∨
      (den=J.emb b ∧ J.emb s=(J.emb b-J.emb a)/J.emb b) := by
    simpa only [ma,mb] using shape
  rcases good with ⟨hbden,hrs⟩ | ⟨haden,hrs⟩ | ⟨hbden,hrs⟩
  · have neq : J.emb b≠0 := hbden ▸ hden
    have eqn : b*s=a := by
      apply J.emb.injective
      change J.emb (b*s)=J.emb a
      rw [map_mul,hrs]; field_simp
    left
    rw [hbden,mb,← pow_mul]
    exact J.first_affine_chart_defect ht hdt hc ha hb hds eqn hia hib
  · have neq : J.emb a≠0 := haden ▸ hden
    have eqn : a*s=b := by
      apply J.emb.injective
      change J.emb (a*s)=J.emb b
      rw [map_mul,hrs]; field_simp
    have h := J.first_fraction_error hb ha hds eqn hib hia hBe hAe
    right
    rw [haden]
    have E : J.emb a*(2*(te+1)*dt)-J.emb b*(4*te*dt) =
        -(4*(te^2-1)*dt) := by rw [ma,mb]; ring
    change ‖(J.emb a)^2*ds-(J.emb a*(2*(te+1)*dt)-J.emb b*(4*te*dt))‖≤1 at h
    rw [E,sub_neg_eq_add] at h
    exact h
  · have neq : J.emb b≠0 := hbden ▸ hden
    have eqn : b*s=b-a := by
      apply J.emb.injective
      change J.emb (b*s)=J.emb (b-a)
      rw [map_mul,map_sub,hrs]; field_simp
    have hic : ‖J.emb (b-a)‖ ≤ 1 := by
      rw [map_sub,sub_eq_add_neg]
      exact ultrametric_one (v:=v) hib (by simpa only [norm_neg] using hia)
    obtain ⟨dc,hc'⟩ := J.first_exists (b-a) hic
    have hcE := J.first_complement_error ha hb hc' hAe hBe
    have h := J.first_fraction_error hc' hb hds eqn hic hib hcE hBe
    right
    rw [hbden]
    have E : J.emb b*(2*(te+1)*dt-4*te*dt)-
        J.emb (b-a)*(2*(te+1)*dt) = -(4*(te^2-1)*dt) := by
      rw [map_sub,ma,mb]
      ring
    change ‖(J.emb b)^2*ds-(J.emb b*(2*(te+1)*dt-4*te*dt)-
      J.emb (b-a)*(2*(te+1)*dt))‖≤1 at h
    rw [E,sub_neg_eq_add] at h
    exact h

/-- All three literal affine defects for the canonical global coefficient
relation, transported through a single actual completion. -/
theorem canonicalDyadicAffineDefect_verified (v : V F)
    (hp : ActualCompletion.prime v = 2) : Numeric.Concrete.CanonicalDyadicAffineDefect v := by
  intro y s den dy ds hy _hs hdy hds hden shape
  let L := ActualCompletion.localF v
  let J : LocalJet v L := localJetOfFinite (v:=v) (ActualCompletion.completionToCp v)
  let j := algebraMap F L
  have H : J.emb.toRingHom.comp j = ActualCompletion.inducingEmbedding v :=
    RingHom.ext (ActualCompletion.completionToCp_algebraMap v)
  exact J.dyadic_three_chart_defect hp hy
    ((J.first_iff_global j H y dy).mpr hdy) ((J.first_iff_global j H s ds).mpr hds)
    shape hden

end
end StrongRudin.FixedPivot.FontaineSource

#print axioms StrongRudin.FixedPivot.FontaineSource.LocalJet.first_fraction_error
#print axioms StrongRudin.FixedPivot.FontaineSource.LocalJet.dyadic_three_chart_defect
#print axioms StrongRudin.FixedPivot.FontaineSource.canonicalDyadicAffineDefect_verified
