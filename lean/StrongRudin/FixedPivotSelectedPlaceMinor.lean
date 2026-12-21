import StrongRudin.FixedPivotGenuineSignedMinor
import StrongRudin.FixedPivotOddPlaceNormalization
namespace StrongRudin.FixedPivot.GlobalFinitePlaces
open StrongRudin.Archimedean StrongRudin.FixedPivot.OddHandoff IsDedekindDomain Ideal.IsDedekindDomain
noncomputable def signedMinorInputAt {F : Type*} [Field F] [NumberField F]
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} (D : Lifts F n x)
    (v : NumberField.FinitePlace F) (odd : (ofNumberField F).prime v ≠ 2)
    {q a : ℤ} (hq : q≠0) (hn : StrictMono n) (xp : ∀ i, 0 < x i)
    (hc : IsCoprime (x 4) q) (hit : ∀ j, (x j)^2=q*(n j:ℤ)+a) :
    SignedMinorInput D ((ofNumberField F).oddRealOrder v odd) ((ofNumberField F).prime v) := by
  let p := (ofNumberField F).prime v
  letI : Fact p.Prime := ⟨(ofNumberField F).isPrime v⟩
  have eq : (StrongRudin.FixedPivot.rationalPrime p).asIdeal=contractedIdeal v := by
    change Ideal.span {(p:ℤ)}=contractedIdeal v
    exact (Int.span_natAbs _).trans (Ideal.span_singleton_generator _)
  letI : v.maximalIdeal.asIdeal.LiesOver (StrongRudin.FixedPivot.rationalPrime p).asIdeal := ⟨eq⟩
  have he : 0 < ((StrongRudin.FixedPivot.rationalPrime p).asIdeal.ramificationIdx' v.maximalIdeal.asIdeal : ℤ) := by
    exact_mod_cast Nat.pos_of_ne_zero
      (ramificationIdx'_ne_zero_of_liesOver v.maximalIdeal.asIdeal (StrongRudin.FixedPivot.rationalPrime p).ne_bot)
  refine genuineSignedMinorInput D _ (v.maximalIdeal.valuation F) he
    (finitePrime_rawExponent_two odd v.maximalIdeal) ?_ ?_ hq hn xp hc hit ?_
  · intro r hr
    simpa using finitePrime_rawExponent_rat (p:=p) v.maximalIdeal hr
  · intro t
    by_cases ht : t=0
    · subst t
      simp [oddRealOrder, rawExponent, normalized, ofNumberField]
    · rw [eq]
      simpa using oddRealOrder_eq_rawRamification v odd ht
  · intro σ s i j hij
    exact (actual_minor_nonzero hn xp (fun k => by rw [hit,add_comm]) σ.val (D.z σ.val)
      (D.z_sq σ.val) s hij).1
#print axioms signedMinorInputAt
end StrongRudin.FixedPivot.GlobalFinitePlaces
