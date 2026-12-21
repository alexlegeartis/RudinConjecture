import StrongRudin.OddNumberFieldCompositumIndex
import StrongRudin.OddNumberFieldKummerDenom
import StrongRudin.OddNumberFieldLocalRadical
import StrongRudin.OddFiniteCompositum
import StrongRudin.OddKummerSigned
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra

open scoped NumberField IntermediateField
namespace StrongRudin
open NumberField IsDedekindDomain WithZero

theorem oddActualKummerIndex
    {K T : Type*} [Field K] [Field T] [NumberField K] [NumberField T] [Algebra K T]
    (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 T))
    [w.asIdeal.LiesOver v.asIdeal]
    (odd : (4 : 𝓞 K) ∉ v.asIdeal)
    (a : K) (ha : a ≠ 0) (t : T) (ht : t^4 = algebraMap K T a) (genT : K⟮t⟯ = ⊤)
    (k : ℕ) (hk : 0 < k) (d j : ℤ) (hd : d ≠ 0)
    (hk' : (4:ℤ) = d*k) (hg : Int.gcd (k:ℤ) j = 1)
    (hm : -(v.valuation K a).log = d*j) :
    w.asIdeal.ramificationIdx (𝓞 K) = k := by
  obtain ⟨π,hπ⟩ := v.valuation_exists_uniformizer K
  obtain ⟨m,u,hml,haπ,hu⟩ := oddActualUniformizerFactor v ha hπ
  have hm' : m = d*j := hml.trans hm
  obtain ⟨M,r,hr,hfin,hgenM,s,hs,hsπ,hgenU⟩ := oddChooseFiniteCompositum (T := T) π k hk
  have : FiniteDimensional K M := hfin
  have : NumberField M := NumberField.of_module_finite K M
  let U := K⟮r⟯
  have : NumberField U := NumberField.of_intermediateField U
  apply oddNumberFieldCompositumIndex (U := U) (M := M) v w k hk π s hπ hsπ hgenU
  · intro q W hWw hWq hqv
    have : q.asIdeal.LiesOver v.asIdeal := hqv
    have : W.asIdeal.LiesOver q.asIdeal := hWq
    have : W.asIdeal.LiesOver v.asIdeal := Ideal.LiesOver.trans W.asIdeal q.asIdeal v.asIdeal
    have h4W : (4 : 𝓞 M) ∉ W.asIdeal := by
      intro h4
      apply odd
      rw [Ideal.over_def W.asIdeal v.asIdeal]
      change algebraMap (𝓞 K) (𝓞 M) 4 ∈ W.asIdeal
      rw [show algebraMap (𝓞 K) (𝓞 M) 4 = (4 : 𝓞 M) from map_ofNat (algebraMap (𝓞 K) (𝓞 M)) 4]
      exact h4
    have hqu : q.valuation U (algebraMap K U u) = 1 := by
      rw [← v.valuation_liesOver U q u, hu, one_pow]
    have π0 : π ≠ 0 := (v.valuation K).ne_zero_iff.mp (hπ ▸ WithZero.exp_ne_zero)
    have r0 : r ≠ 0 := by
      intro h
      rw [h, zero_pow hk.ne'] at hr
      exact ((map_ne_zero _).mpr π0) hr.symm
    have hdm : j*4 = (k:ℤ)*m := by rw [hk', hm']; ring
    have hres : (algebraMap T M t / r^j)^4 = algebraMap U M (algebraMap K U u) := by
      rw [← IsScalarTower.algebraMap_apply K U M]
      apply oddKummerUnitRescale (algebraMap K M π) r (algebraMap K M a)
        (algebraMap T M t) (algebraMap K M u) k m j r0 hr
      · rw [haπ, map_mul, map_zpow₀]
      · rw [← map_pow, ht, ← IsScalarTower.algebraMap_apply K T M]
      · exact hdm
    have hgen1 : Algebra.adjoin U {algebraMap T M t} = ⊤ := by
      rw [← IntermediateField.adjoin_toSubalgebra]
      rw [oddCompositumSwapGenerator t r genT hgenM]
      rfl
    have hs0 : s ≠ 0 := by
      intro h
      rw [h, map_zero] at hs
      exact r0 hs.symm
    have hgens : Algebra.adjoin U {algebraMap T M t / r^j} = ⊤ := by
      rw [show algebraMap T M t / r^j = algebraMap U M (s^(-j)) * algebraMap T M t by
        rw [map_zpow₀, hs, zpow_neg, div_eq_mul_inv, mul_comm]]
      rw [oddNumberFieldScaleAdjoin _ (zpow_ne_zero _ hs0), hgen1]
    exact oddNumberFieldLocalRadical q W.asIdeal (Ideal.over_def W.asIdeal q.asIdeal).symm
      _ _ 4 hgens hqu (by simpa using h4W) hres
  · exact oddNumberFieldKummerDenom v w k d j hd hk' hg a t ht hm

#print axioms StrongRudin.oddActualKummerIndex
end StrongRudin
