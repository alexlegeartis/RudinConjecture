import StrongRudin.Benchmark

/-! A violation of the count, or a nonstandard equality at a record, gives
the same normalized short list. Zero is an integer square. -/
namespace StrongRudin
open RudinABC

def Record (N : ℕ) : Prop := 8 ≤ N ∧ bench (N-1) < bench N

def SuperClaim : Prop :=
  ∀ N : ℕ, Record N → ∀ q a : ℤ, 0 < q → Squarefree (Int.gcd a q) →
    (QZ N q a = bench N ↔ q = 24 ∧ a = 1)

def Unique52 : Prop :=
  ∀ N : ℕ, N ≤ 52 → Record N → ∀ q a : ℤ, 0 < q → Squarefree (Int.gcd a q) →
    QZ N q a = bench N → q = 24 ∧ a = 1

def Good (N : ℕ) : Prop :=
  (∀ q a : ℤ, q ≠ 0 → QZ N q a ≤ bench N) ∧
  (Record N → ∀ q a : ℤ, 0 < q → Squarefree (Int.gcd a q) →
    QZ N q a = bench N → q = 24 ∧ a = 1)

def Prior (N : ℕ) : Prop :=
  ∀ M, 6 ≤ M → M < N → ∀ q a : ℤ, q ≠ 0 → QZ M q a ≤ bench M

structure Short (N K : ℕ) (q a : ℤ) : Prop where
  long : 53 ≤ N
  positive : 0 < q
  primitive : IsCoprime a q
  different : ¬ (q = 24 ∧ a = 1)
  count : QZ N q a = K
  many : 13 ≤ K
  excess : bench (N-1) < K
  prior : Prior N
  start : IsSquare a
  finish : IsSquare (q*((N:ℤ)-1)+a)

theorem lower_hits {N : ℕ} (hn : 53 ≤ N) : 12 ≤ bench (N-1) :=
  bench_lower (j := 11) (lt_of_le_of_lt (by decide : idx 11 ≤ 51) (by omega))

theorem last_square {N : ℕ} {q a : ℤ} (hn : 53 ≤ N) (hq : q ≠ 0)
    (hp : Prior N) (he : bench (N-1) < QZ N q a) :
    IsSquare (q*((N:ℤ)-1)+a) := by
  by_contra h
  have sub : squareIndices N q a ⊆ squareIndices (N-1) q a := by
    intro i hi
    rw [mem_squareIndices] at hi ⊢
    refine ⟨?_,hi.2⟩
    by_contra! hn'
    have e : (i:ℤ) = (N:ℤ)-1 := by omega
    exact h (e ▸ hi.2)
  have hle : QZ N q a ≤ QZ (N-1) q a := Finset.card_le_card sub
  exact he.not_ge (hle.trans (hp (N-1) (by omega) (by omega) q a hq))

theorem first_square {N : ℕ} {q a : ℤ} (hn : 53 ≤ N) (hq : q ≠ 0)
    (hp : Prior N) (he : bench (N-1) < QZ N q a) : IsSquare a := by
  rw [← reverse_QZ] at he
  have hh := last_square hn (neg_ne_zero.mpr hq) hp he
  convert hh using 1
  ring

/-- A nontrivial squarefree gcd forces all hits into one residue class.
As the initial term is a square, this class is zero. -/
theorem primitive_of_record {N : ℕ} {q a : ℤ}
    (hn : 53 ≤ N) (hq : 0 < q) (hs : Squarefree (Int.gcd a q))
    (hp : Prior N) (he : bench (N-1) < QZ N q a) : IsCoprime a q := by
  classical
  by_contra hbad
  let g := Int.gcd a q
  have hg : 0 < g := Nat.pos_of_ne_zero hs.ne_zero
  have hg2 : 2 ≤ g := by
    have h : g ≠ 1 := fun hh => hbad (Int.isCoprime_iff_gcd_eq_one.mpr hh)
    omega
  obtain ⟨A,Q,hcop,ha,hqe⟩ := Int.exists_gcd_one hg
  have hQ : 0 < Q := ((mul_pos_iff.mp (hqe ▸ hq : 0 < Q*(g:ℤ))).resolve_right
    (fun h => (not_lt_of_ge (Int.natCast_nonneg g)) h.2)).1
  have div (i : ℕ) (hi : IsSquare (q*(i:ℤ)+a)) : ∃ v : ℤ, A+Q*(i:ℤ) = g*v^2 := by
    apply (isSquare_sq_mul_squarefree_iff (by decide : 0 < (1:ℕ)) hs _).mp
    change a = A * (g:ℤ) at ha
    change q = Q * (g:ℤ) at hqe
    rw [ha, hqe] at hi
    convert hi using 1
    change (1:ℤ)^2 * (g:ℤ) * _ = _
    ring
  have h0 : IsSquare (q*(0:ℕ)+a) := by simpa using first_square hn hq.ne' hp he
  obtain ⟨u,hu⟩ := div 0 h0
  simp only [Nat.cast_zero, mul_zero, add_zero] at hu
  obtain ⟨r,s,hrs⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hcop
  have hcop' : IsCoprime (g:ℤ) Q := by
    refine ⟨r*u^2,s,?_⟩
    rw [hu] at hrs
    linear_combination hrs
  have hits (i : ℕ) (hi : i ∈ squareIndices N q a) :
      g ∣ i ∧ i/g ∈ squareIndices (N-1) Q (u^2) := by
    rw [mem_squareIndices] at hi
    obtain ⟨v,hv⟩ := div i hi.2
    have hd : (g:ℤ) ∣ Q*(i:ℤ) := ⟨v^2-u^2, by linear_combination hv - hu⟩
    have hgi : g ∣ i := Int.natCast_dvd.mp (hcop'.dvd_of_dvd_mul_left hd)
    have hm := Nat.mul_div_cancel' hgi
    refine ⟨hgi,(mem_squareIndices ..).mpr ⟨?_,v,?_⟩⟩
    · have := Nat.mul_le_mul_right (i/g) hg2
      omega
    · have hm' : (g:ℤ)*((i/g:ℕ):ℤ) = i := by exact_mod_cast hm
      apply mul_left_cancel₀ (show (g:ℤ) ≠ 0 by omega)
      linear_combination hv - hu + Q * hm'
  have hle : QZ N q a ≤ QZ (N-1) Q (u^2) := by
    unfold QZ
    refine Finset.card_le_card_of_injOn (fun i => i/g) (fun i hi => (hits i hi).2) ?_
    intro i hi j hj h
    change i/g = j/g at h
    exact (Nat.mul_div_cancel' (hits i hi).1).symm.trans
      ((congrArg (g * ·) h).trans (Nat.mul_div_cancel' (hits j hj).1))
  exact he.not_ge (hle.trans (hp (N-1) (by omega) (by omega) Q (u^2) hQ.ne'))

theorem make_short {N : ℕ} {q a : ℤ} (hn : 53 ≤ N) (hp : Prior N)
    (hq : 0 < q) (hc : IsCoprime a q) (hd : ¬ (q = 24 ∧ a = 1))
    (he : bench (N-1) < QZ N q a) : Short N (QZ N q a) q a :=
  ⟨hn,hq,hc,hd,rfl,by have := lower_hits hn; omega,he,hp,
    first_square hn hq.ne' hp he, last_square hn hq.ne' hp he⟩

theorem from_short (h52 : Through52) (u52 : Unique52)
    (elim : ∀ N K q a, Short N K q a → False) : Claim ∧ SuperClaim := by
  classical
  have all : ∀ N : ℕ, 6 ≤ N → Good N := by
    intro N
    induction N using Nat.strong_induction_on with
    | h N ih =>
      intro hn
      by_cases ht : N ≤ 52
      · exact ⟨h52 N hn ht, u52 N ht⟩
      have hl : 53 ≤ N := by omega
      have hp : Prior N := fun M hm hmn => (ih M hmn hm).1
      have reduce (q a : ℤ) (hq : 0 < q) : QZ N q a ≤ bench N := by
        by_contra! he
        have hprev := lt_of_le_of_lt (bench_mono (Nat.sub_le N 1)) he
        have hmany := lower_hits hl
        have hne : (squareIndices N q a).Nonempty := Finset.card_pos.mp
          (show 0 < QZ N q a by omega)
        obtain ⟨M,Q,A,hm,hQ,hc,heq⟩ := normalize_positive N q a hq hne
        have he' : bench N < QZ M Q A := by omega
        have hm6 : 6 ≤ M := by have := QZ_le_length M Q A; omega
        have hmn : M = N := by
          by_contra h
          exact he'.not_ge ((hp M hm6 (by omega) Q A hQ.ne').trans (bench_mono hm))
        subst M
        have hd : ¬ (Q = 24 ∧ A = 1) := by
          rintro ⟨rfl,rfl⟩
          exact (lt_irrefl (bench N)) he'
        exact elim _ _ _ _ (make_short hl hp hQ hc hd (by omega))
      constructor
      · intro q a hq
        rcases lt_or_gt_of_ne hq with h|h
        · rw [← reverse_QZ]
          exact reduce _ _ (by omega)
        · exact reduce q a h
      · intro hr q a hq hs he
        by_contra hd
        have hh := hr.2.trans_eq he.symm
        exact elim _ _ _ _ (make_short hl hp hq (primitive_of_record hl hq hs hp hh) hd hh)
  constructor
  · exact fun N hn => (all N hn).1
  · intro N hr q a hq hs
    refine ⟨(all N (by have := hr.1; omega)).2 hr q a hq hs, ?_⟩
    rintro ⟨rfl,rfl⟩
    rfl

end StrongRudin
