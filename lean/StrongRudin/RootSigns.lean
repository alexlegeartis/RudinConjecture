import StrongRudin.Parity
import StrongRudin.SignLift
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.Prime.Lemmas

/-! Sign columns at all prime powers of Q = q/4. Passing to half
differences treats the dyadic and odd columns by the same argument. -/
namespace StrongRudin
open RudinABC Finset

/-- Ordered square terms of a primitive progression, with a square at zero. -/
structure RootData (K : ℕ) (q a : ℤ) where
  Q : ℕ
  positive : 0 < Q
  even : 2 ∣ Q
  step : q = 4*(Q:ℤ)
  primitive : IsCoprime a q
  b : ℤ
  base : b^2 = a
  n : Fin K → ℕ
  inc : StrictMono n
  bound : ∀ i, 8*n i ≤ 3*K^2
  x : Fin K → ℤ
  pos : ∀ i, 0 < x i
  hit : ∀ i, x i ^ 2 = a + q*n i

theorem Short.root_data {N K : ℕ} {q a : ℤ} (h : Short N K q a) :
    Nonempty (RootData K q a) := by
  have hq := h.positive
  obtain ⟨m,hm⟩ := h.eight
  let Q := 2*m.toNat
  have step : q = 4*(Q:ℤ) := by dsimp [Q];omega
  have ha : 0 < a := by
    obtain ⟨b,hb⟩ := h.start
    have hz : 0 ≤ a := by rw [hb]; exact mul_self_nonneg _
    by_contra! hle
    have d : q ∣ a := by rw [show a = 0 by omega];exact dvd_zero _
    have hu := Int.isUnit_iff_natAbs_eq.mp (h.primitive.symm.isUnit_of_dvd d)
    omega
  let S := squareIndices N q a
  have card : S.card = K := h.count
  let n := S.orderEmbOfFin card
  have hn (i : Fin K) : n i < N ∧ IsSquare (q*n i+a) :=
    (mem_squareIndices ..).mp (S.orderEmbOfFin_mem card i)
  have ub (i : Fin K) : 8*n i ≤ 3*K^2 := by
    have mk := h.many
    have r : root (K-1) ≤ 3*K := by unfold root;split <;> omega
    have e := root_identity (K-1)
    have le := Nat.pow_le_pow_left r 2
    rw [mul_pow] at le
    have := span_bound h.excess
    have := (hn i).1
    omega
  have hits (i : Fin K) : ∃ x : ℤ, 0 < x ∧ x^2 = a+q*n i := by
    obtain ⟨z,hz⟩ := (hn i).2
    have hp : 0 < q*n i + a := by positivity
    refine ⟨|z|,abs_pos.mpr ?_,?_⟩
    · intro he
      rw [he, zero_mul] at hz
      omega
    · rw [sq_abs, sq, ← hz, add_comm]
  choose x px hx using hits
  obtain ⟨b,hb⟩ := h.start
  exact ⟨⟨Q,by dsimp [Q]; omega,dvd_mul_right _ _,step,h.primitive,b,
    by rw [sq,hb],n,n.strictMono,ub,x,px,hx⟩⟩

namespace RootData
variable {K : ℕ} {q a : ℤ} (d : RootData K q a)

def block (p : ℕ) := p^d.Q.factorization p

def sign (p : ℕ) (i : Fin K) : ℤ :=
  if 2*(d.block p:ℤ) ∣ d.x i - d.b then 1 else -1

theorem sign_cases (p : ℕ) (i : Fin K) : d.sign p i = 1 ∨ d.sign p i = -1 := by
  unfold sign
  split <;> simp

theorem block_prod : (∏ p ∈ d.Q.primeFactors, d.block p) = d.Q :=
  (Nat.prod_primeFactors_pow_factorization d.positive.ne').symm

theorem block_dvd {p : ℕ} (hp : p ∈ d.Q.primeFactors) : d.block p ∣ d.Q := by
  exact (dvd_prod_of_mem d.block hp).trans (dvd_of_eq d.block_prod)

theorem block_pos {p : ℕ} (hp : p ∈ d.Q.primeFactors) : 0 < d.block p :=
  pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem prime_not_base {p : ℕ} (hp : p ∈ d.Q.primeFactors) : ¬ (p:ℤ) ∣ d.b := by
  have hq : (p:ℤ) ∣ q := by
    rw [d.step]
    exact dvd_mul_of_dvd_right (Int.ofNat_dvd.mpr (Nat.dvd_of_mem_primeFactors hp)) _
  have hc := d.primitive.symm.of_isCoprime_of_dvd_left hq
  have pr := Nat.prime_iff_prime_int.mp (Nat.prime_of_mem_primeFactors hp)
  intro h
  apply pr.not_isUnit
  apply hc.isUnit_of_dvd
  rw [← d.base,sq]
  exact dvd_mul_of_dvd_left h _

/-- The extra factor two is part of every signed congruence. -/
theorem signed {p : ℕ} (hp : p ∈ d.Q.primeFactors) (i : Fin K) :
    2*(d.block p:ℤ) ∣ d.x i - d.sign p i * d.b := by
  have eq : (d.x i - d.b)*(d.x i + d.b) = 4*(d.Q:ℤ)*d.n i := by
    rw [mul_comm (d.x i - d.b), ← sq_sub_sq, d.hit, d.base, ← d.step]
    ring
  have two : (2:ℤ) ∣ d.x i - d.b := by
    have dv : (2:ℤ) ∣ (d.x i - d.b)*(d.x i + d.b) :=
      ⟨2*d.Q*d.n i,by rw [eq];ring⟩
    rcases (Nat.prime_iff_prime_int.mp Nat.prime_two).dvd_or_dvd dv with l|r <;>
      norm_num at * <;> omega
  obtain ⟨u,hu⟩ := two
  have hv : d.x i + d.b = 2*(u+d.b) := by omega
  have mult : (d.block p:ℤ) ∣ u*(u+d.b) := by
    have h : u*(u+d.b) = d.Q*(d.n i:ℤ) := by
      rw [hu,hv] at eq
      linarith
    rw [h]
    exact dvd_mul_of_dvd_left (Int.ofNat_dvd.mpr (d.block_dvd hp)) _
  unfold sign
  split
  next yes => simpa using yes
  next no =>
    rw [neg_one_mul, sub_neg_eq_add,hv]
    apply mul_dvd_mul_left
    have pr := Nat.prime_iff_prime_int.mp (Nat.prime_of_mem_primeFactors hp)
    simp only [block,Nat.cast_pow] at mult ⊢
    apply pr.pow_dvd_of_dvd_mul_left _ _ mult
    intro left
    have right : ¬ (p:ℤ) ∣ u+d.b := by
      intro h
      exact d.prime_not_base hp (by simpa using dvd_sub h left)
    apply no
    rw [hu]
    apply mul_dvd_mul_left
    simp only [block,Nat.cast_pow]
    exact pr.pow_dvd_of_dvd_mul_right _ right mult

/-- The sixth-power divisibility used for each selected odd column. -/
theorem lifted {p : ℕ} (hp : p ∈ d.Q.primeFactors) (i : Fin K) :
    (d.block p:ℤ)^6 ∣ (256*d.b^11)*d.sign p i - d.x i * liftPoly a (q*d.n i) :=
  sign_lift (d.sign_cases p i) d.base (d.hit i)
    ((dvd_mul_left _ _).trans (d.signed hp i))

theorem roots_ne {i j : Fin K} (h : i ≠ j) : d.x i ≠ d.x j := by
  intro he
  have eq := d.hit i
  rw [he,d.hit] at eq
  have hq : 0 < q := by rw [d.step];have := d.positive;positivity
  have hh := mul_left_cancel₀ hq.ne' (add_left_cancel eq)
  exact h (d.inc.injective (by exact_mod_cast hh.symm))

/-- Combine the signed congruences at distinct prime powers, keeping
the common factor two only once. -/
theorem combine {S : Finset ℕ} (sub : S ⊆ d.Q.primeFactors) {z : ℤ}
    (evenZ : 2 ∣ z) (localDvd : ∀ p ∈ S, 2*(d.block p:ℤ) ∣ z) :
    2*(↑(∏ p ∈ S, d.block p):ℤ) ∣ z := by
  obtain ⟨u,hu⟩ := evenZ
  rw [hu,Nat.cast_prod]
  apply mul_dvd_mul_left
  apply Finset.prod_dvd_of_coprime
  · intro i hi j hj ne
    change IsCoprime (d.block i:ℤ) (d.block j:ℤ)
    simp only [block,Nat.cast_pow]
    apply IsCoprime.pow
    rw [Int.isCoprime_iff_gcd_eq_one,Int.gcd_natCast_natCast]
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (sub hi))
      (Nat.prime_of_mem_primeFactors (sub hj))).mpr ne
  · intro k hk
    exact Int.dvd_of_mul_dvd_mul_left (by decide : (2:ℤ) ≠ 0) (hu ▸ localDvd k hk)

theorem two_mem : 2 ∈ d.Q.primeFactors :=
  Nat.mem_primeFactors.mpr ⟨Nat.prime_two,d.even,d.positive.ne'⟩

theorem half (i : Fin K) : (2:ℤ) ∣ d.x i - d.b := by
  have h := (dvd_mul_right (2:ℤ) (d.block 2)).trans (d.signed d.two_mem i)
  rcases d.sign_cases 2 i with e|e <;> rw [e] at h <;> norm_num at h <;> omega

theorem same_dvd (i j : Fin K) :
    2*(↑(∏ p ∈ d.Q.primeFactors with d.sign p i = d.sign p j, d.block p):ℤ) ∣
      d.x i - d.x j := by
  apply d.combine (S := d.Q.primeFactors.filter (fun p => d.sign p i = d.sign p j))
    (filter_subset _ _) (z := d.x i - d.x j)
  · have := d.half i
    have := d.half j
    omega
  · intro p hp
    obtain ⟨mem,eq⟩ := mem_filter.mp hp
    have hi := d.signed mem i
    rw [eq] at hi
    simpa only [sub_sub_sub_cancel_right] using dvd_sub hi (d.signed mem j)

theorem opposite_dvd (i j : Fin K) :
    2*(↑(∏ p ∈ d.Q.primeFactors with d.sign p i ≠ d.sign p j, d.block p):ℤ) ∣
      d.x i + d.x j := by
  apply d.combine (S := d.Q.primeFactors.filter (fun p => d.sign p i ≠ d.sign p j))
    (filter_subset _ _) (z := d.x i + d.x j)
  · have := d.half i
    have := d.half j
    omega
  · intro p hp
    obtain ⟨mem,ne⟩ := mem_filter.mp hp
    have e : d.sign p i = -d.sign p j := by
      rcases d.sign_cases p i with l|l <;> rcases d.sign_cases p j with r|r <;> omega
    have a := dvd_add (d.signed mem i) (d.signed mem j)
    rw [e,neg_mul,sub_neg_eq_add] at a
    rw [show d.x i + d.sign p j * d.b + (d.x j - d.sign p j * d.b) =
      d.x i + d.x j by ring] at a
    exact a

end RootData
end StrongRudin
