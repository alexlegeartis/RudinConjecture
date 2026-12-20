import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.NumberTheory.RamificationInertia.Valuation
import Mathlib.NumberTheory.NumberField.Completion.FinitePlace
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.Data.Nat.Prime.Int


namespace StrongRudin.FixedPivot
open WithZero IsDedekindDomain

/-- The actual height-one point of Spec Z associated with p. -/
def rationalPrime (p : ℕ) [Fact p.Prime] : HeightOneSpectrum ℤ where
  asIdeal := Ideal.span {(p:ℤ)}
  isPrime := (Ideal.span_singleton_prime (by exact_mod_cast (Fact.out : p.Prime).ne_zero)).mpr
    (Nat.prime_iff_prime_int.mp Fact.out)
  ne_bot := by simp [(Fact.out : p.Prime).ne_zero]

theorem rationalPrime_intValuation {p : ℕ} [Fact p.Prime] {x : ℤ} (hx : x ≠ 0) :
    (rationalPrime p).intValuation x = exp (-(multiplicity (p : ℤ) x : ℤ)) := by
  rw [(rationalPrime p).intValuation_eq_exp_neg_multiplicity hx]
  have hf : FiniteMultiplicity (p:ℤ) x := by
    simp [Int.finiteMultiplicity_iff, (Fact.out : p.Prime).ne_one, hx]
  have he : multiplicity (Ideal.span {(p:ℤ)}) (Ideal.span {x}) = multiplicity (p:ℤ) x := by
    apply multiplicity_eq_of_emultiplicity_eq_some
    rw [Ideal.emultiplicity_eq_emultiplicity_span (a := (p:ℤ)) (b := x), hf.emultiplicity_eq_multiplicity]
  simp only [rationalPrime,he]

theorem rationalPrime_valuation_div {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    (rationalPrime p).valuation ℚ ((a:ℚ)/(b:ℚ)) =
      exp ((multiplicity (p:ℤ) b : ℤ) - (multiplicity (p:ℤ) a : ℤ)) := by
  change (rationalPrime p).valuation ℚ (algebraMap ℤ ℚ a / algebraMap ℤ ℚ b) = _
  rw [map_div₀, HeightOneSpectrum.valuation_of_algebraMap,
    HeightOneSpectrum.valuation_of_algebraMap, rationalPrime_intValuation ha,
    rationalPrime_intValuation hb, ← exp_sub]
  congr 1
  omega

theorem rationalPrime_valuation {p : ℕ} [Fact p.Prime] {x : ℚ} (hx : x ≠ 0) :
    (rationalPrime p).valuation ℚ x = exp (-padicValRat p x) := by
  obtain ⟨a,b,hb',rfl⟩ := IsFractionRing.div_surjective (A := ℤ) x
  have hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb'
  have ha : a ≠ 0 := by
    intro h
    subst a
    simp at hx
  change (rationalPrime p).valuation ℚ ((a:ℚ)/(b:ℚ)) = exp (-padicValRat p ((a:ℚ)/(b:ℚ)))
  rw [rationalPrime_valuation_div ha hb,
    padicValRat.div (by exact_mod_cast ha) (by exact_mod_cast hb),
    padicValRat.of_int,padicValRat.of_int,
    padicValInt.of_ne_one_ne_zero (Fact.out : p.Prime).ne_one ha,
    padicValInt.of_ne_one_ne_zero (Fact.out : p.Prime).ne_one hb]
  congr 1
  omega

/-- The specific valuation of a finite prime over p extends v_p with
exactly the ramification-index scale used by the local chart. -/
theorem finitePrime_valuation_rat {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (w : HeightOneSpectrum (NumberField.RingOfIntegers F))
    [w.asIdeal.LiesOver (rationalPrime p).asIdeal] {r : ℚ} (hr : r ≠ 0) :
    w.valuation F (algebraMap ℚ F r) = exp
      (-((rationalPrime p).asIdeal.ramificationIdx' w.asIdeal : ℤ)*padicValRat p r) := by
  rw [← HeightOneSpectrum.valuation_liesOver F (rationalPrime p) w,
    rationalPrime_valuation hr, ← exp_nsmul]
  congr 1
  rw [Int.nsmul_eq_mul]
  ring

/-- Additive raw exponent of the actual Mathlib discrete valuation. -/
noncomputable def rawExponent {F : Type*} [Field F] (V : Valuation F ℤᵐ⁰)
    (x : F) : ℤ := -(V x).log

theorem rawExponent_mul {F : Type*} [Field F] (V : Valuation F ℤᵐ⁰)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) :
    rawExponent V (x*y) = rawExponent V x + rawExponent V y := by
  unfold rawExponent
  rw [map_mul, log_mul (V.ne_zero_iff.mpr hx) (V.ne_zero_iff.mpr hy), neg_add]

theorem rawExponent_neg {F : Type*} [Field F] (V : Valuation F ℤᵐ⁰) (x : F) :
    rawExponent V (-x) = rawExponent V x := by simp [rawExponent,V.map_neg]

theorem rawExponent_add {F : Type*} [Field F] (V : Valuation F ℤᵐ⁰)
    {x y : F} (hx : x ≠ 0) (hy : y ≠ 0) (hxy : x+y ≠ 0) :
    min (rawExponent V x) (rawExponent V y) ≤ rawExponent V (x+y) := by
  have h := V.map_add x y
  unfold rawExponent
  rcases le_total (V x) (V y) with hle | hle
  · rw [max_eq_right hle] at h
    exact (min_le_right ..).trans (neg_le_neg ((log_le_log
      (V.ne_zero_iff.mpr hxy) (V.ne_zero_iff.mpr hy)).mpr h))
  · rw [max_eq_left hle] at h
    exact (min_le_left ..).trans (neg_le_neg ((log_le_log
      (V.ne_zero_iff.mpr hxy) (V.ne_zero_iff.mpr hx)).mpr h))

theorem finitePrime_rawExponent_rat {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (w : HeightOneSpectrum (NumberField.RingOfIntegers F))
    [w.asIdeal.LiesOver (rationalPrime p).asIdeal] {r : ℚ} (hr : r ≠ 0) :
    rawExponent (w.valuation F) (algebraMap ℚ F r) =
      ((rationalPrime p).asIdeal.ramificationIdx' w.asIdeal : ℤ)*padicValRat p r := by
  rw [rawExponent, finitePrime_valuation_rat (p := p) w hr,log_exp,neg_mul,neg_neg]

theorem finitePrime_rawExponent_two {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (w : HeightOneSpectrum (NumberField.RingOfIntegers F))
    [w.asIdeal.LiesOver (rationalPrime p).asIdeal] :
    rawExponent (w.valuation F) (2:F) = 0 := by
  have hz : padicValInt p (2:ℤ) = 0 := by
    by_contra hn
    have h := (padicValInt_dvd_iff (p:=p) 1 (2:ℤ)).mpr (Or.inr (by omega))
    have hd : (p:ℤ) ∣ 2 := by simpa using h
    have hd' : p ∣ 2 := by exact_mod_cast hd
    have hle := Nat.le_of_dvd (by decide : 0 < 2) hd'
    have hlo := (Fact.out : p.Prime).two_le
    omega
  rw [show (2:F) = algebraMap ℚ F ((2:ℤ):ℚ) by simp,
    finitePrime_rawExponent_rat (p := p) w (by norm_num),
    padicValRat.of_int, hz, Nat.cast_zero, mul_zero]

#print axioms finitePrime_rawExponent_two
#print axioms finitePrime_rawExponent_rat
#print axioms finitePrime_valuation_rat
#print axioms rationalPrime_valuation
#print axioms rationalPrime_valuation_div
end StrongRudin.FixedPivot


namespace StrongRudin.FixedPivot

/-- Exact sign exponents for two normalized units in a valued extension.
The flag records which of their reductions agree (the difference has
positive valuation), and multiplication certifies the other branch.
The additive valuation is used only away from zero. -/
theorem signed_pair_exact {F : Type*} [Field F] (v : F → ℤ)
    (vmul : ∀ {r s}, r ≠ 0 → s ≠ 0 → v (r*s) = v r+v s)
    (vadd : ∀ {r s}, r ≠ 0 → s ≠ 0 → r+s ≠ 0 →
      min (v r) (v s) ≤ v (r+s))
    (vneg : ∀ r, v (-r) = v r) (h2 : (2:F) ≠ 0) (v2 : v (2:F) = 0)
    {y z : F} (hy : y ≠ 0) (hz : z ≠ 0) (vy : v y = 0) (vz : v z = 0)
    (hd : y-z ≠ 0) (hs : y+z ≠ 0) {delta : ℤ}
    (he : v (y^2-z^2) = delta) (hp : 0 < delta) :
    (0 < v (y-z) ∧ v (y-z) = delta ∧ v (y+z) = 0) ∨
    (0 < v (y+z) ∧ v (y+z) = delta ∧ v (y-z) = 0) := by
  have hnd := vadd hy (neg_ne_zero.mpr hz) (by rwa [← sub_eq_add_neg])
  rw [← sub_eq_add_neg, vy, vneg, vz, min_self] at hnd
  have hns := vadd hy hz hs
  rw [vy,vz,min_self] at hns
  have hsum : v (y-z)+v (y+z) = delta := by
    rw [← vmul hd hs, show (y-z)*(y+z)=y^2-z^2 by ring, he]
  have ht : (y-z)+(y+z) = 2*y := by ring
  have hc := vadd hd hs (ht ▸ mul_ne_zero h2 hy)
  rw [ht, vmul h2 hy, v2, vy] at hc
  rw [min_le_iff] at hc
  rcases hc with hc | hc
  · exact Or.inr ⟨by omega,by omega,by omega⟩
  · exact Or.inl ⟨by omega,by omega,by omega⟩

/-- Transfer rational valuation of the normalized square difference to
the exact sign exponents when the extension uses normalization e. -/
theorem chartA_exact_exponents {F : Type*} [Field F] [CharZero F] (v : F → ℤ)
    (vmul : ∀ {r s}, r ≠ 0 → s ≠ 0 → v (r*s) = v r+v s)
    (vadd : ∀ {r s}, r ≠ 0 → s ≠ 0 → r+s ≠ 0 →
      min (v r) (v s) ≤ v (r+s))
    (vneg : ∀ r, v (-r) = v r) (h2 : (2:F) ≠ 0) (v2 : v (2:F) = 0)
    {p : ℕ} {e : ℤ} (hepos : 0 < e)
    (vrat : ∀ r : ℚ, r ≠ 0 → v ((r:ℚ):F) = e*padicValRat p r)
    {y z : F} {ri rj : ℚ} (hri : ri ≠ 0) (hrj : rj ≠ 0)
    (hij : ri-rj ≠ 0) (hri0 : padicValRat p ri = 0) (hrj0 : padicValRat p rj = 0)
    (hy : y ≠ 0) (hz : z ≠ 0)
    (hy2 : y^2 = (ri:F)) (hz2 : z^2 = (rj:F))
    (hd : y-z ≠ 0) (hs : y+z ≠ 0)
    {u ai aj g : ℤ} (hpair : padicValRat p (ri-rj) = 2*u+g-ai-aj)
    (hp : 0 < 2*u+g-ai-aj) :
    let delta := e*(2*u+g-ai-aj)
    (0 < v (y-z) ∧ v (y-z) = delta ∧ v (y+z) = 0) ∨
    (0 < v (y+z) ∧ v (y+z) = delta ∧ v (y-z) = 0) := by
  have vy : v y = 0 := by
    have hv := vrat ri hri
    rw [← hy2, pow_two, vmul hy hy, hri0, mul_zero] at hv
    omega
  have vz : v z = 0 := by
    have hv := vrat rj hrj
    rw [← hz2, pow_two, vmul hz hz, hrj0, mul_zero] at hv
    omega
  have hv : v (y^2-z^2) = e*(2*u+g-ai-aj) := by
    have hv := vrat (ri-rj) hij
    rw [Rat.cast_sub,← hy2,← hz2,hpair] at hv
    exact hv
  exact signed_pair_exact v vmul vadd vneg h2 v2 hy hz vy vz hd hs hv (mul_pos hepos hp)

/-- Undoing the two radical divisions, the sum of the exponents across
the two relative signs is exactly e(2u+g). Thus the expected exponent
of one unnormalized minor equals e(u+g/2), not just a bound. -/
theorem chartA_raw_two_sign_sum {F : Type*} [Field F] (v : F → ℤ)
    (vmul : ∀ {r s}, r ≠ 0 → s ≠ 0 → v (r*s) = v r+v s)
    {y z zi zj : F} (hi : zi ≠ 0) (hj : zj ≠ 0)
    (hd : y-z ≠ 0) (hs : y+z ≠ 0) {e u ai aj g : ℤ}
    (vi : 2*v zi = e*ai) (vj : 2*v zj = e*aj)
    (hex : (v (y-z) = e*(2*u+g-ai-aj) ∧ v (y+z) = 0) ∨
      (v (y+z) = e*(2*u+g-ai-aj) ∧ v (y-z) = 0)) :
    v ((zi*zj)*(y-z)) + v ((zi*zj)*(y+z)) = e*(2*u+g) := by
  rw [vmul (mul_ne_zero hi hj) hd, vmul (mul_ne_zero hi hj) hs, vmul hi hj]
  rcases hex with ⟨hm,hp⟩ | ⟨hp,hm⟩ <;> rw [hm,hp] <;> linarith only [vi,vj,
    show e*(2*u+g-ai-aj) = e*(2*u+g)-e*ai-e*aj by ring]

/-- The Chart A hypothesis 2u > max(ai,aj) forces strictly
positive pair budget because the index difference has valuation
at least min(ai,aj). -/
theorem chartA_pair_budget_pos {u ai aj g : ℤ}
    (hi : ai < 2*u) (hj : aj < 2*u) (hmin : min ai aj ≤ g) :
    0 < 2*u+g-ai-aj := by
  rcases le_total ai aj with h | h
  · rw [min_eq_left h] at hmin
    omega
  · rw [min_eq_right h] at hmin
    omega

/-- Both raw minors are exactly obtained by undoing normalization.
The plus case is the opposite sign on the second input. -/
theorem raw_normalized_minors {F : Type*} [Field F] {xi xj zi zj : F}
    (hi : zi ≠ 0) (hj : zj ≠ 0) :
    zi*zj*(xi/zi-xj/zj) = xi*zj-xj*zi ∧
    zi*zj*(xi/zi+xj/zj) = xi*zj+xj*zi := by
  constructor <;> field_simp

#print axioms chartA_raw_two_sign_sum
#print axioms chartA_exact_exponents
end StrongRudin.FixedPivot

namespace StrongRudin.FixedPivot
open IsDedekindDomain Ideal.IsDedekindDomain

/-- The actual place w above odd p supplies every valuation axiom
for the exact Chart A signs. The radical-square inputs are explicit. -/
theorem chartA_at_finitePrime {F : Type*} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    (w : HeightOneSpectrum (NumberField.RingOfIntegers F))
    [w.asIdeal.LiesOver (rationalPrime p).asIdeal]
    {y z : F} {ri rj : ℚ} (hri : ri ≠ 0) (hrj : rj ≠ 0) (hij : ri-rj ≠ 0)
    (hri0 : padicValRat p ri = 0) (hrj0 : padicValRat p rj = 0)
    (hy : y ≠ 0) (hz : z ≠ 0) (hy2 : y^2 = (ri:F)) (hz2 : z^2 = (rj:F))
    (hd : y-z ≠ 0) (hs : y+z ≠ 0) {u ai aj g : ℤ}
    (hpair : padicValRat p (ri-rj) = 2*u+g-ai-aj) (hbud : 0 < 2*u+g-ai-aj) :
    let v := rawExponent (w.valuation F)
    let e : ℤ := (rationalPrime p).asIdeal.ramificationIdx' w.asIdeal
    let delta := e*(2*u+g-ai-aj)
    (0 < v (y-z) ∧ v (y-z) = delta ∧ v (y+z) = 0) ∨
    (0 < v (y+z) ∧ v (y+z) = delta ∧ v (y-z) = 0) := by
  have he : 0 < ((rationalPrime p).asIdeal.ramificationIdx' w.asIdeal : ℤ) := by
    exact_mod_cast Nat.pos_of_ne_zero
      (ramificationIdx'_ne_zero_of_liesOver w.asIdeal (rationalPrime p).ne_bot)
  exact chartA_exact_exponents (rawExponent (w.valuation F))
    (rawExponent_mul _) (rawExponent_add _) (rawExponent_neg _) (by norm_num)
    (finitePrime_rawExponent_two hp w) he
    (fun r hr => by simpa using finitePrime_rawExponent_rat (p := p) w hr)
    hri hrj hij hri0 hrj0 hy hz hy2 hz2 hd hs hpair hbud

#print axioms chartA_at_finitePrime
end StrongRudin.FixedPivot

