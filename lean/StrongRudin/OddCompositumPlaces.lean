import StrongRudin.UniformizerRadicalRamification
import Mathlib.RingTheory.DedekindDomain.Different
import Mathlib.RingTheory.Ideal.GoingUp

namespace StrongRudin
open IsDedekindDomain

/-- Preserve the chosen place of the actual radical field when lifting to
the compositum, and get the auxiliary place by contraction of that same lift. -/
theorem oddCompositumPlaces
    {A T U M : Type*}
    [CommRing A] [IsDedekindDomain A] [CommRing T] [IsDedekindDomain T]
    [CommRing U] [IsDedekindDomain U] [CommRing M] [IsDedekindDomain M]
    [Algebra A T] [Algebra A U] [Algebra T M] [Algebra U M]
    [Algebra A M] [IsScalarTower A T M] [IsScalarTower A U M]
    [Algebra.IsIntegral T M] [FaithfulSMul T M] [FaithfulSMul A U]
    (v : HeightOneSpectrum A) (w : HeightOneSpectrum T)
    [w.asIdeal.LiesOver v.asIdeal] :
    ∃ (q : HeightOneSpectrum U) (W : HeightOneSpectrum M),
      W.asIdeal.LiesOver w.asIdeal ∧ W.asIdeal.LiesOver q.asIdeal ∧
      q.asIdeal.LiesOver v.asIdeal := by
  have : w.asIdeal.IsMaximal := w.isPrime.isMaximal w.ne_bot
  obtain ⟨J,hJ,hJW⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := M) w.asIdeal
  have : J.IsMaximal := hJ
  have : J.LiesOver w.asIdeal := hJW
  have hJ0 : J ≠ ⊥ := by
    intro h
    have hw : w.asIdeal = Ideal.comap (algebraMap T M) J := Ideal.over_def _ _
    rw [h] at hw
    apply w.ne_bot
    rw [hw]
    ext x
    change (algebraMap T M x ∈ (⊥ : Ideal M)) ↔ x ∈ (⊥ : Ideal T)
    simp [map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective T M)]
  let W : HeightOneSpectrum M := ⟨J, hJ.isPrime, hJ0⟩
  let pU : Ideal U := J.comap (algebraMap U M)
  have hbase : v.asIdeal = pU.comap (algebraMap A U) := by
    rw [Ideal.comap_comap, ← IsScalarTower.algebraMap_eq A U M]
    have : J.LiesOver v.asIdeal := Ideal.LiesOver.trans J w.asIdeal v.asIdeal
    exact Ideal.over_def _ _
  have hp0 : pU ≠ ⊥ := by
    intro h
    have h' : v.asIdeal = Ideal.comap (algebraMap A U) (⊥ : Ideal U) := h ▸ hbase
    apply v.ne_bot
    rw [h']
    ext x
    change (algebraMap A U x ∈ (⊥ : Ideal U)) ↔ x ∈ (⊥ : Ideal A)
    simp [map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective A U)]
  let q : HeightOneSpectrum U := ⟨pU, Ideal.comap_isPrime _ _, hp0⟩
  exact ⟨q,W,hJW,⟨rfl⟩,⟨hbase⟩⟩

/-- Take relative indices only at one compatible compositum lift. -/
theorem oddCompositumIndex
    {A T U M : Type*}
    [CommRing A] [IsDedekindDomain A] [CommRing T] [IsDedekindDomain T]
    [CommRing U] [IsDedekindDomain U] [CommRing M] [IsDedekindDomain M]
    [Algebra A T] [Algebra A U] [Algebra T M] [Algebra U M]
    [Algebra A M] [IsScalarTower A T M] [IsScalarTower A U M]
    [Module.Flat T M] [Module.Flat U M]
    (w : Ideal T) (q : Ideal U) (W : Ideal M)
    [W.LiesOver w] [W.LiesOver q]
    (k : ℕ) (aux : q.ramificationIdx A = k) (unit : W.ramificationIdx U = 1)
    (denom : k ∣ w.ramificationIdx A) :
    w.ramificationIdx A = k := by
  have h := (Ideal.ramificationIdx_tower (R := A) w W).symm.trans
    (Ideal.ramificationIdx_tower (R := A) q W)
  rw [aux, unit, mul_one] at h
  exact Nat.dvd_antisymm ⟨W.ramificationIdx T,h.symm⟩ denom

#print axioms StrongRudin.oddCompositumPlaces
#print axioms StrongRudin.oddCompositumIndex
end StrongRudin
