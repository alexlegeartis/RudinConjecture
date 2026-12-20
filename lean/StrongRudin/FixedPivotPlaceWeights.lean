import StrongRudin.FixedPivot
import Mathlib.Algebra.BigOperators.Finprod

namespace StrongRudin.FixedPivot
open Real Finset
open scoped BigOperators
noncomputable section

/-- Input from the usual normed finite places of one number field.
The global identity is requested only on rational primes, not generic marks.
It is the finite-place norm formula on the integer p. -/
structure GlobalFinitePlaces (F V : Type*) [Field F] where
  degree : ℕ
  degree_pos : 0 < degree
  abv : V → F → ℝ
  prime : V → ℕ
  isPrime : ∀ v, (prime v).Prime
  positive : ∀ v {x}, x ≠ 0 → 0 < abv v x
  mul : ∀ v x y, abv v (x*y) = abv v x * abv v y
  neg : ∀ v x, abv v (-x) = abv v x
  triangle : ∀ v x y, abv v (x+y) ≤ max (abv v x) (abv v y)
  support_finite : ∀ {x}, x ≠ 0 → (fun v => abv v x).HasFiniteMulSupport
  prime_lt_one : ∀ v, abv v (prime v : F) < 1
  other_prime_unit : ∀ v (p : ℕ), p.Prime → prime v ≠ p → abv v (p:F) = 1
  finite_norm_prime : ∀ (p : ℕ), p.Prime →
    (∏ᶠ v, abv v (p:F)) = ((p:ℝ)^degree)⁻¹

namespace GlobalFinitePlaces
variable {F V : Type*} [Field F] (P : GlobalFinitePlaces F V)

def logScale (v : V) : ℝ := -log (P.prime v:ℝ) / log (P.abv v (P.prime v:F))

def normalized (v : V) (x : F) : ℝ := P.logScale v * log (P.abv v x)

def mass (v : V) : ℝ :=
  -log (P.abv v (P.prime v:F))/(P.degree*log (P.prime v:ℝ))

variable [CharZero F]

omit [CharZero F] in
theorem prime_log_pos (v : V) : 0 < log (P.prime v:ℝ) :=
  log_pos (by exact_mod_cast (P.isPrime v).one_lt)

theorem localPrime_log_neg (v : V) : log (P.abv v (P.prime v:F)) < 0 :=
  log_neg (P.positive v (by exact_mod_cast (P.isPrime v).ne_zero)) (P.prime_lt_one v)

theorem logScale_pos (v : V) : 0 < P.logScale v :=
  div_pos_of_neg_of_neg (neg_neg_of_pos (P.prime_log_pos v)) (P.localPrime_log_neg v)

theorem mass_pos (v : V) : 0 < P.mass v := by
  unfold mass
  exact div_pos (neg_pos.mpr (P.localPrime_log_neg v))
    (mul_pos (by exact_mod_cast P.degree_pos) (P.prime_log_pos v))

theorem mass_normalized (v : V) (x : F) :
    P.mass v * P.normalized v x = log (P.abv v x)/P.degree := by
  have D : (P.degree:ℝ) ≠ 0 := by exact_mod_cast P.degree_pos.ne'
  unfold mass normalized logScale
  field_simp [(P.prime_log_pos v).ne', (P.localPrime_log_neg v).ne, D]

omit [CharZero F] in
theorem normalized_mul (v : V) {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    P.normalized v (x*y) = P.normalized v x + P.normalized v y := by
  rw [normalized,P.mul,log_mul (P.positive v hx).ne' (P.positive v hy).ne',mul_add]
  rfl

omit [CharZero F] in
theorem normalized_neg (v : V) (x : F) :
    P.normalized v (-x) = P.normalized v x := by
  simp only [normalized,P.neg]

theorem normalized_triangle (v : V) {x y : F}
    (hz : x+y ≠ 0) :
    P.normalized v (x+y) ≤ max (P.normalized v x) (P.normalized v y) := by
  unfold normalized
  rcases le_total (P.abv v x) (P.abv v y) with h|h
  · have t : log (P.abv v (x+y)) ≤ log (P.abv v y) :=
      log_le_log (P.positive v hz) ((P.triangle v x y).trans_eq (max_eq_right h))
    exact (mul_le_mul_of_nonneg_left t (P.logScale_pos v).le).trans (le_max_right _ _)
  · have t : log (P.abv v (x+y)) ≤ log (P.abv v x) :=
      log_le_log (P.positive v hz) ((P.triangle v x y).trans_eq (max_eq_left h))
    exact (mul_le_mul_of_nonneg_left t (P.logScale_pos v).le).trans (le_max_left _ _)

/-- All places above p occur in the support of the rational integer p. -/
theorem prime_fiber_finite (p : ℕ) (hp : p.Prime) :
    {v : V | P.prime v = p}.Finite := by
  refine (P.support_finite (x := (p:F)) (by exact_mod_cast hp.ne_zero)).subset ?_
  intro v hv
  change P.abv v (p:F) ≠ 1
  rw [← hv]
  exact (P.prime_lt_one v).ne

/-- A complete prime fiber has total degree mass one. No degree-sum
axiom about finite completions is needed: take the log of the usual
finite-place norm formula for the rational prime p. -/
theorem prime_fiber_weight (p : ℕ) (hp : p.Prime) :
    (∑ v ∈ (P.prime_fiber_finite p hp).toFinset, P.mass v) = 1 := by
  classical
  let S := (P.prime_fiber_finite p hp).toFinset
  have hs : (fun v => P.abv v (p:F)).mulSupport ⊆ S := by
    intro v hv
    change P.abv v (p:F) ≠ 1 at hv
    change v ∈ S
    apply (Set.Finite.mem_toFinset (P.prime_fiber_finite p hp)).mpr
    change P.prime v = p
    by_contra h
    exact hv (P.other_prime_unit v p hp h)
  have hprod : (∏ v ∈ S, P.abv v (p:F)) = ((p:ℝ)^P.degree)⁻¹ := by
    rw [← finprod_eq_prod_of_mulSupport_subset _ hs, P.finite_norm_prime p hp]
  have sumeq : ∑ v ∈ S, log (P.abv v (p:F)) = -(P.degree:ℝ)*log (p:ℝ) := by
    rw [← log_prod (fun v _ => (P.positive v (by exact_mod_cast hp.ne_zero)).ne'),
      hprod,log_inv,log_pow]
    ring
  have denom : 0 < (P.degree:ℝ)*log (p:ℝ) :=
    mul_pos (by exact_mod_cast P.degree_pos) (log_pos (by exact_mod_cast hp.one_lt))
  change ∑ v ∈ S, P.mass v = 1
  calc
    _ = ∑ v ∈ S, (-log (P.abv v (p:F)))/((P.degree:ℝ)*log (p:ℝ)) := by
      apply sum_congr rfl
      intro v hv
      have h : P.prime v = p := (Set.Finite.mem_toFinset (P.prime_fiber_finite p hp)).mp hv
      simp only [mass,h]
    _ = _ := by
      simp only [div_eq_mul_inv]
      rw [← sum_mul,sum_neg_distrib,sumeq]
      simp only [neg_mul,neg_neg,mul_inv_cancel₀ denom.ne']

/-- Retain every place above 2, every place above a-priori exceptional
primes, and every place above primes supporting any of the input elements.
In particular, no retained prime fiber is partial. -/
def markedPrimes {ι : Type*} (f : ι → F) (exceptional : Set ℕ) : Set ℕ :=
  {2} ∪ exceptional ∪ P.prime '' (⋃ i, (fun v => P.abv v (f i)).mulSupport)

omit [CharZero F] in
theorem markedPrimes_finite {ι : Type*} [Finite ι] (f : ι → F)
    (hf : ∀ i, f i ≠ 0) (exceptional : Set ℕ) (he : exceptional.Finite) :
    (P.markedPrimes f exceptional).Finite := by
  unfold markedPrimes
  exact ((Set.finite_singleton _).union he).union
    ((Set.finite_iUnion fun i => P.support_finite (hf i)).image P.prime)

def retainedPlaces {ι : Type*} (f : ι → F) (exceptional : Set ℕ) : Set V :=
  P.prime ⁻¹' (P.markedPrimes f exceptional)

theorem retainedPlaces_finite {ι : Type*} [Finite ι] (f : ι → F)
    (hf : ∀ i, f i ≠ 0) (exceptional : Set ℕ) (he : exceptional.Finite) :
    (P.retainedPlaces f exceptional).Finite := by
  let E := P.markedPrimes f exceptional
  let _ : Finite E := (P.markedPrimes_finite f hf exceptional he)
  have h : (⋃ p : E, {v : V | P.prime v = p.val}).Finite := by
    apply Set.finite_iUnion
    intro p
    by_cases hp : p.val.Prime
    · exact P.prime_fiber_finite p.val hp
    · have eq : {v : V | P.prime v = p.val} = ∅ := by
        ext v
        exact iff_false_intro fun hv => hp (hv ▸ P.isPrime v)
      rw [eq]
      exact Set.finite_empty
  refine h.subset ?_
  intro v hv
  exact Set.mem_iUnion.mpr ⟨⟨P.prime v,hv⟩,rfl⟩

omit [CharZero F] in
theorem off_support_unit {ι : Type*} (f : ι → F) (exceptional : Set ℕ)
    {v : V} (hv : v ∉ P.retainedPlaces f exceptional) (i : ι) :
    P.abv v (f i) = 1 := by
  by_contra h
  apply hv
  exact Or.inr ⟨v,Set.mem_iUnion.mpr ⟨i,h⟩,rfl⟩

omit [CharZero F] in
theorem off_support_log {ι : Type*} (f : ι → F) (exceptional : Set ℕ)
    {v : V} (hv : v ∉ P.retainedPlaces f exceptional) (i : ι) :
    P.normalized v (f i) = 0 := by
  rw [normalized, P.off_support_unit f exceptional hv i,log_one,mul_zero]

omit [CharZero F] in
theorem off_support_prime {ι : Type*} (f : ι → F) (exceptional : Set ℕ)
    {v : V} (hv : v ∉ P.retainedPlaces f exceptional) :
    P.prime v ≠ 2 ∧ P.prime v ∉ exceptional := by
  exact ⟨fun h => hv (Or.inl (Or.inl h)),fun h => hv (Or.inl (Or.inr h))⟩


/-- The rational restriction is now a theorem, not part of the input:
the normalized place log of k is −v_p(k) log p. -/
theorem normalized_nat (v : V) (k : ℕ) (hk : 0 < k) :
    P.normalized v (k:F) = -(k.factorization (P.prime v):ℝ)*log (P.prime v:ℝ) := by
  have hlocal : P.normalized v (P.prime v:F) = -log (P.prime v:ℝ) := by
    unfold normalized logScale
    exact div_mul_cancel₀ _ (P.localPrime_log_neg v).ne
  have h1 : P.abv v (1:F) = 1 := by
    have hx := P.positive v (one_ne_zero : (1:F) ≠ 0)
    have h := P.mul v (1:F) 1
    rw [one_mul] at h
    nlinarith [sq_nonneg (P.abv v (1:F)-1)]
  refine induction_on_primes (motive := fun k => 0 < k →
    P.normalized v (k:F) = -(k.factorization (P.prime v):ℝ)*log (P.prime v:ℝ)) ?_ ?_ ?_ k hk
  · omega
  · intro _
    simp [normalized,h1]
  · intro p a pp ih hpa
    have a0 : a ≠ 0 := by
      intro ha
      subst a
      simp at hpa
    have fa : (p*a).factorization (P.prime v) =
        p.factorization (P.prime v)+a.factorization (P.prime v) := by
      rw [Nat.factorization_mul pp.ne_zero a0]
      rfl
    rw [Nat.cast_mul,P.normalized_mul v (by exact_mod_cast pp.ne_zero)
      (by exact_mod_cast a0),ih (Nat.pos_of_ne_zero a0),fa,Nat.cast_add]
    by_cases h : P.prime v = p
    · subst p
      rw [hlocal,(P.isPrime v).factorization_self]
      push_cast
      ring
    · have hp0 : p.factorization (P.prime v) = 0 := by
        rw [pp.factorization]
        simp [h]
      rw [hp0]
      simp only [normalized,P.other_prime_unit v p pp h,log_one,mul_zero,Nat.cast_zero,zero_add]


/-- Exact depth of the vanishing coordinate after division by a unit maximum. -/
def markDepth (v : V) (a b : F) : ℝ :=
  max (P.normalized v a) (P.normalized v b) -
    min (min (P.normalized v a) (P.normalized v b)) (P.normalized v (b-a))

omit [CharZero F] in
theorem markDepth_nonneg (v : V) (a b : F) : 0 ≤ P.markDepth v a b :=
  sub_nonneg.mpr ((min_le_left _ _).trans ((min_le_left _ _).trans (le_max_left _ _)))

theorem max_minus_mean_eq_markDepth (v : V) {a b : F}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : b-a ≠ 0) :
    max (P.normalized v a) (P.normalized v b) -
        (P.normalized v a + P.normalized v b + P.normalized v (b-a))/3 =
      P.markDepth v a b/3 := by
  have bab : (b-a)+a ≠ 0 := by simpa using hb
  have aba : b + -(b-a) ≠ 0 := by simpa [sub_eq_add_neg,add_comm] using ha
  have bann : b + -a ≠ 0 := by simpa [sub_eq_add_neg] using hc
  have hA := P.normalized_triangle v aba
  have hB := P.normalized_triangle v bab
  have hC := P.normalized_triangle v bann
  rw [show b + -(b-a)=a by ring,P.normalized_neg] at hA
  rw [sub_add_cancel,max_comm] at hB
  rw [← sub_eq_add_neg,P.normalized_neg,max_comm] at hC
  unfold markDepth
  generalize ha' : P.normalized v a = A at hA hB hC ⊢
  generalize hb' : P.normalized v b = B at hA hB hC ⊢
  generalize hc' : P.normalized v (b-a) = C at hA hB hC ⊢
  rcases le_total A B with h|h
  · rw [max_eq_right h] at hC
    rw [max_eq_right h,min_eq_left h]
    rcases le_total C A with hCA|hAC
    · rw [max_eq_left hCA] at hB
      rw [min_eq_right hCA]
      linarith only [h,hB]
    · rw [max_eq_right hAC] at hB
      rw [min_eq_left hAC]
      linarith only [hB,hC]
  · rw [max_eq_left h] at hC
    rw [max_eq_left h,min_eq_right h]
    rcases le_total C B with hCB|hBC
    · rw [max_eq_left hCB] at hA
      rw [min_eq_right hCB]
      linarith only [h,hA]
    · rw [max_eq_right hBC] at hA
      rw [min_eq_left hBC]
      linarith only [hA,hC]

omit [CharZero F] in
/-- Pointwise cutoff result. It does not presume that the spectral payoff
vanishes at every unmarked reduction: one also requires integrality of
the differential in the ordinary unramified chart. -/
theorem off_support_markDepth {ι : Type*} (f : ι → F) (exceptional : Set ℕ)
    {v : V} (hv : v ∉ P.retainedPlaces f exceptional) (i j k : ι)
    (e : f j-f i=f k) (derivativeLog : ℝ) (hderiv : 0 ≤ derivativeLog) :
    P.markDepth v (f i) (f j) = 0 ∧
      min (P.markDepth v (f i) (f j)) derivativeLog = 0 := by
  have eq : P.markDepth v (f i) (f j) = 0 := by
    rw [markDepth,e,P.off_support_log f exceptional hv i,P.off_support_log f exceptional hv j,
      P.off_support_log f exceptional hv k,max_self,min_self,min_self,sub_self]
  exact ⟨eq,by rw [eq,min_eq_left hderiv]⟩


/-- The copy of a retained prime fiber in the finite window list still has
unit mass. In particular choose p=2, which is retained by construction. -/
theorem retainedFiber_weight {ι : Type*} (f : ι → F) (exceptional : Set ℕ)
    [Fintype (P.retainedPlaces f exceptional)] (p : ℕ) (hp : p.Prime)
    (keep : p ∈ P.markedPrimes f exceptional) :
    (∑ v : P.retainedPlaces f exceptional with P.prime v.val=p, P.mass v.val) = 1 := by
  classical
  let S := (univ : Finset (P.retainedPlaces f exceptional)).filter (fun v => P.prime v.val=p)
  let m : (P.retainedPlaces f exceptional) ↪ V := Function.Embedding.subtype _
  have hm : S.map m = (P.prime_fiber_finite p hp).toFinset := by
    ext v
    rw [mem_map,(Set.Finite.mem_toFinset (P.prime_fiber_finite p hp))]
    change (∃ w ∈ S, w.val = v) ↔ P.prime v = p
    simp only [S,mem_filter,mem_univ,true_and]
    constructor
    · rintro ⟨w,hw,he⟩
      exact he ▸ hw
    · intro hv
      exact ⟨⟨v,show P.prime v ∈ _ from hv.symm ▸ keep⟩,hv,rfl⟩
  change ∑ v ∈ S, P.mass v.val = 1
  rw [← P.prime_fiber_weight p hp,← hm, sum_map]
  rfl

theorem retainedDyadic_weight {ι : Type*} (f : ι → F) (exceptional : Set ℕ)
    [Fintype (P.retainedPlaces f exceptional)] :
    (∑ v : P.retainedPlaces f exceptional with P.prime v.val=2, P.mass v.val) = 1 :=
  P.retainedFiber_weight f exceptional 2 Nat.prime_two (Or.inl (Or.inl rfl))

end GlobalFinitePlaces
end
end StrongRudin.FixedPivot
#print axioms StrongRudin.FixedPivot.GlobalFinitePlaces.prime_fiber_weight
#print axioms StrongRudin.FixedPivot.GlobalFinitePlaces.retainedPlaces_finite
#print axioms StrongRudin.FixedPivot.GlobalFinitePlaces.off_support_log
#print axioms StrongRudin.FixedPivot.GlobalFinitePlaces.normalized_nat
#print axioms StrongRudin.FixedPivot.GlobalFinitePlaces.max_minus_mean_eq_markDepth
#print axioms StrongRudin.FixedPivot.GlobalFinitePlaces.off_support_markDepth
#print axioms StrongRudin.FixedPivot.GlobalFinitePlaces.retainedDyadic_weight
