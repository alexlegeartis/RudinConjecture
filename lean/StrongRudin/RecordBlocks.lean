import StrongRudin.EightRecords

/-! Reduce the eight record classifications to a single exclusion on
primitive lists. A first failure has no shorter record block. -/
namespace StrongRudin
open RudinABC Finset

namespace RecordBlock

/-- Bit r records whether r is a square modulo 64. -/
private def allowed (r : ℕ) : Bool := Nat.testBit 144680414395695635 (r % 64)

private theorem residue {x : ℤ} (hs : IsSquare x) : allowed (x % 64).toNat = true := by
  obtain ⟨z,rfl⟩ := hs
  have t : ∀ i : Fin 64, allowed (((i.val:ℤ)*i.val)%64).toNat = true := by decide +kernel
  have h := t ⟨(z%64).toNat,by omega⟩
  rw [Int.toNat_of_nonneg (by omega),← Int.mul_emod] at h
  exact h

private def tally (q a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => tally q a n + if allowed (q*n+a) then 1 else 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 8000 in
private theorem odd_table : ∀ a : Fin 64, allowed a.val = true →
    ∀ t : Fin 32, ∀ k : Fin 8,
      tally (2*t.val+1) a.val (idx (k.val+4)+1) ≤ k.val+4 := by decide +kernel

private theorem count_le (N : ℕ) (q a : ℤ) :
    QZ N q a ≤ tally (q%64).toNat (a%64).toNat N := by
  induction N with
  | zero => exact (QZ_le_length 0 q a)
  | succ N ih =>
    have sub : squareIndices (N+1) q a ⊆ insert N (squareIndices N q a) := by
      intro i hi
      obtain ⟨lt,h⟩ := (mem_squareIndices ..).mp hi
      exact mem_insert.mpr (or_iff_not_imp_left.mpr fun hn =>
        (mem_squareIndices ..).mpr ⟨by omega,h⟩)
    rw [tally]
    by_cases hs : IsSquare (q*N+a)
    · have yes : allowed ((q%64).toNat*N+(a%64).toNat) = true := by
        have h := residue hs
        unfold allowed at *
        have e : ((q%64).toNat*N+(a%64).toNat)%64 = ((q*N+a)%64).toNat%64 := by
          apply Int.natCast_inj.mp
          rw [Int.natCast_mod,Int.natCast_mod,Int.natCast_add,Int.natCast_mul,
            Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),
            Int.toNat_of_nonneg (by omega),show ((64:ℕ):ℤ) = 64 by decide, Int.emod_emod]
          rw [Int.add_emod,Int.add_emod (q*N),Int.mul_emod,Int.mul_emod q,
            Int.emod_emod,Int.emod_emod]
        rwa [e]
      rw [if_pos yes]
      exact (card_le_card sub).trans ((card_insert_le _ _).trans (Nat.add_le_add_right ih 1))
    · have sub' : squareIndices (N+1) q a ⊆ squareIndices N q a := by
        intro i hi
        rcases mem_insert.mp (sub hi) with rfl|h
        · exact (hs ((mem_squareIndices ..).mp hi).2).elim
        · exact h
      exact (card_le_card sub').trans (ih.trans (Nat.le_add_right _ _))


/-- An odd step misses the required count at each of the eight thresholds.
The initial term here is already a hit. -/
theorem even {j : ℕ} (lo : 4 ≤ j) (hi : j ≤ 11) {q a : ℤ}
    (ha : IsSquare a) (hc : j+1 ≤ QZ (idx j+1) q a) : q % 2 = 0 := by
  by_contra h
  have le := hc.trans (count_le _ _ _)
  have t := odd_table ⟨(a%64).toNat,by omega⟩ (residue ha)
    ⟨(q%64).toNat/2,by omega⟩ ⟨j-4,by omega⟩
  dsimp only at t
  rw [show 2*((q%64).toNat/2)+1 = (q%64).toNat by omega,
    show j-4+4 = j by omega] at t
  omega


/-- A possible exception at the first failed threshold. The list need
only consist of hits. It need not comprise all the hits of the progression. -/
structure Candidate (j : ℕ) (q a : ℤ) (n : ℕ → ℕ) : Prop where
  lo : 4 ≤ j
  hi : j ≤ 11
  positive : 0 < q
  primitive : IsCoprime a q
  eight : 8 ∣ q
  nonstandard : q ≠ 24
  zero : n 0 = 0
  inc : ∀ i k, i < k → k ≤ j → n i < n k
  hit : ∀ i ≤ j, IsSquare (q*n i+a)
  span : n j ≤ idx j
  undilated : ∀ d : ℕ, 2 ≤ d → (∀ i ≤ j, d ∣ n i) → False
  sparse : ∀ i k, 4 ≤ k → k < j → i+k ≤ j → n i + idx k < n (i+k)

/-- A single exclusion problem on primitive ordered lists. -/
def Exclusion : Prop := ∀ j q a n, Candidate j q a n → False

private def Row (j : ℕ) :=
  ∀ q a : ℤ, 0 < q → Squarefree (Int.gcd a q) →
    j+1 ≤ QZ (idx j+1) q a → q = 24 ∧ a = 1

private theorem count {j N : ℕ} {q a : ℤ} {n : ℕ → ℕ}
    (inc : ∀ i k, i < k → k ≤ j → n i < n k)
    (hit : ∀ i ≤ j, IsSquare (q*n i+a)) (span : n j < N) :
    j+1 ≤ QZ N q a := by
  have sub : (range (j+1)).image n ⊆ squareIndices N q a := by
    intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    have le : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
    refine (mem_squareIndices ..).mpr ⟨?_,hit i le⟩
    rcases le.eq_or_lt with rfl|lt
    · exact span
    · exact (inc i j lt le_rfl).trans span
  have bd := card_le_card sub
  have inj : Set.InjOn n (range (j+1)) := by
    intro i hi k hk e
    have hi' := mem_range.mp hi
    have hk' := mem_range.mp hk
    exact le_antisymm (le_of_not_gt fun lt => (inc k i lt (by omega)).ne e.symm)
      (le_of_not_gt fun lt => (inc i k lt (by omega)).ne e)
  rw [card_image_of_injOn inj,card_range] at bd
  exact bd

private theorem half_bound {j : ℕ} (lo : 4 ≤ j) (hi : j ≤ 11)
    (prev : ∀ k, 4 ≤ k → k < j → Row k)
    (q a : ℤ) (hp : 0 < q) : QZ (idx j / 2 + 1) q a ≤ j := by
  by_cases hj : j = 4
  · subst j
    exact (QZ_le_length _ _ _).trans (by decide)
  by_contra! bad
  have ne : (squareIndices (idx j/2+1) q a).Nonempty := card_pos.mp (by
    change 0 < QZ _ _ _
    omega)
  obtain ⟨L,Q,A,hl,hQ,hc,eq⟩ := normalize_positive _ _ _ hp ne
  have cut : ∀ i : Fin 12, 5 ≤ i.val → idx i.val / 2 ≤ idx (i.val-1) := by decide
  have bound : L ≤ idx (j-1)+1 := Nat.le_trans hl (Nat.add_le_add_right
    (cut ⟨j,by omega⟩ (by dsimp; omega)) _)
  have sub : squareIndices L Q A ⊆ squareIndices (idx (j-1)+1) Q A := by
    intro i hm
    rw [mem_squareIndices] at hm ⊢
    exact ⟨hm.1.trans_le bound,hm.2⟩
  have hcard : QZ L Q A ≤ QZ (idx (j-1)+1) Q A := card_le_card sub
  have sf : Squarefree (Int.gcd A Q) := by
    rw [Int.isCoprime_iff_gcd_eq_one.mp hc]
    exact squarefree_one
  obtain ⟨rfl,rfl⟩ := prev (j-1) (by omega) (by omega) Q A hQ sf (by omega)
  have gap := idx_strict (show j-1 < j by omega)
  have h : QZ L 24 1 ≤ j := bench_le (by omega)
  omega


private theorem no_dilation {j : ℕ} {q a : ℤ} {n : ℕ → ℕ}
    (lo : 4 ≤ j) (hi : j ≤ 11) (prev : ∀ k, 4 ≤ k → k < j → Row k)
    (hp : 0 < q) (inc : ∀ i k, i < k → k ≤ j → n i < n k)
    (hit : ∀ i ≤ j, IsSquare (q*n i+a)) (span : n j ≤ idx j) :
    ∀ d : ℕ, 2 ≤ d → (∀ i ≤ j, d ∣ n i) → False := by
  intro d hd div
  have he (i : ℕ) (hi : i ≤ j) := Nat.mul_div_cancel' (div i hi)
  have hp' : 0 < q*(d:ℤ) := mul_pos hp (by omega)
  apply (half_bound lo hi prev _ a hp').not_gt
  apply count (n := fun i => n i / d)
  · intro i k lt hk
    by_contra! bad
    have le := Nat.mul_le_mul_left d bad
    rw [he i (by omega),he k hk] at le
    exact (inc _ _ lt hk).not_ge le
  · intro i h
    have e : (d:ℤ)*((n i/d:ℕ):ℤ) = n i := by exact_mod_cast he i h
    rw [mul_assoc,e]
    exact hit i h
  · have := Nat.mul_le_mul_right (n j/d) hd
    have := he j le_rfl
    omega

private theorem coprime {q a : ℤ} {n : ℕ → ℕ} {j : ℕ}
    (sq : IsSquare a) (sf : Squarefree (Int.gcd a q))
    (hit : ∀ i ≤ j, IsSquare (q*n i+a))
    (nod : ∀ d : ℕ, 2 ≤ d → (∀ i ≤ j, d ∣ n i) → False) :
    IsCoprime a q := by
  let g := Int.gcd a q
  have hg : 0 < g := Nat.pos_of_ne_zero sf.ne_zero
  apply Int.isCoprime_iff_gcd_eq_one.mpr
  by_contra bad
  apply nod g (by change g ≠ 1 at bad; omega)
  obtain ⟨A,Q,c,ha,hq⟩ := Int.exists_gcd_one hg
  change a = A * (g:ℤ) at ha
  change q = Q * (g:ℤ) at hq
  have cancel (z : ℤ) (h : IsSquare (z*(g:ℤ))) : (g:ℤ) ∣ z := by
    obtain ⟨u,hu⟩ := (isSquare_sq_mul_squarefree_iff (by decide : 0 < (1:ℕ)) sf z).mp
      (by change IsSquare ((1:ℤ)^2 * (g:ℤ) * z); simpa [mul_comm] using h)
    exact ⟨u^2,hu⟩
  have da := cancel A (ha ▸ sq)
  have cp : IsCoprime (g:ℤ) Q := by
    obtain ⟨u,v,h⟩ := Int.isCoprime_iff_gcd_eq_one.mpr c
    obtain ⟨w,hw⟩ := da
    refine ⟨u*w,v,?_⟩
    rw [hw] at h
    linear_combination h
  intro i h
  have dz := cancel (Q*n i+A) (by
    rw [show (Q*n i+A)*(g:ℤ) = q*n i+a by rw [ha,hq]; ring]
    exact hit i h)
  have dn : (g:ℤ) ∣ (n i:ℤ) :=
    cp.dvd_of_dvd_mul_left ((dvd_add_left da).mp dz)
  exact_mod_cast dn


private theorem classify {j : ℕ} (lo : 4 ≤ j) (hi : j ≤ 11)
    (prev : ∀ k, 4 ≤ k → k < j → Row k) (ex : Exclusion)
    {q a : ℤ} (hp : 0 < q) (sf : Squarefree (Int.gcd a q))
    (n : ℕ → ℕ) (zero : n 0 = 0)
    (inc : ∀ i k, i < k → k ≤ j → n i < n k)
    (hit : ∀ i ≤ j, IsSquare (q*n i+a)) (span : n j ≤ idx j) :
    q = 24 ∧ a = 1 := by
  have sq : IsSquare a := by simpa [zero] using hit 0 (Nat.zero_le _)
  have nod := no_dilation lo hi prev hp inc hit span
  have cp := coprime sq sf hit nod
  have many := count inc hit (Nat.lt_succ_of_le span)
  by_cases eq : q = 24
  · subst q
    exact ⟨rfl,step24_unique lo sq cp many⟩
  have dv : 8 ∣ q := by
    by_contra bad
    exact nod 2 le_rfl fun i hi' => Nat.dvd_of_mod_eq_zero
      (even_hit_index hp sq cp (even lo hi sq many) bad (hit i hi'))
  exfalso
  refine ex j q a n ⟨lo,hi,hp,cp,dv,eq,zero,inc,hit,span,nod,?_⟩
  intro i k kl kh fit
  by_contra! small
  have hcount : k+1 ≤ QZ (idx k+1) q (a+q*n i) := by
    apply count (n := fun t => n (i+t)-n i)
    · intro u v lt bound
      have low : n i ≤ n (i+u) := by
        rcases (Nat.le_add_right i u).eq_or_lt with h|h
        · rw [← h]
        · exact (inc _ _ h (by omega)).le
      have := inc (i+u) (i+v) (by omega) (by omega)
      omega
    · intro t ht
      have low : n i ≤ n (i+t) := by
        rcases (Nat.le_add_right i t).eq_or_lt with h|h
        · rw [← h]
        · exact (inc _ _ h (by omega)).le
      rw [Nat.cast_sub low,show q*((n (i+t):ℤ)-n i)+(a+q*n i) = q*n (i+t)+a by ring]
      exact hit _ (by omega)
    · omega
  have sf' : Squarefree (Int.gcd (a+q*n i) q) := by rw [Int.gcd_add_mul_left_left]; exact sf
  exact eq (prev k kl kh _ _ hp sf' hcount).1

/-- Shorter records rule out both common dilations and every proper
record block, leaving just the lists in `Candidate`. -/
theorem eightRecords_iff_exclusion : EightRecords ↔ Exclusion := by
  constructor
  · intro h j q a n v
    have sf : Squarefree (Int.gcd a q) := by
      rw [Int.isCoprime_iff_gcd_eq_one.mp v.primitive]
      exact squarefree_one
    exact v.nonstandard (h _ v.lo v.hi _ _ v.positive sf
      (count v.inc v.hit (Nat.lt_succ_of_le v.span))).1
  intro ex
  suffices rows : ∀ j, 4 ≤ j → j ≤ 11 → Row j from rows
  intro j
  induction j using Nat.strong_induction_on with
  | h j ih =>
    intro lo hi q a hp sf enough
    let S := squareIndices (idx j+1) q a
    have many : j+1 ≤ S.card := enough
    let x (i : ℕ) := if h : i < S.card then S.orderEmbOfFin rfl ⟨i,h⟩ else 0
    have hits (i : ℕ) (h : i ≤ j) : x i < idx j+1 ∧ IsSquare (q*x i+a) := by
      apply (mem_squareIndices ..).mp
      simp only [x,dif_pos (show i < S.card by omega)]
      exact S.orderEmbOfFin_mem rfl _
    have strict (i k : ℕ) (lt : i < k) (h : k ≤ j) : x i < x k := by
      simp only [x,dif_pos (show i < S.card by omega),dif_pos (show k < S.card by omega)]
      exact (S.orderEmbOfFin rfl).strictMono lt
    have low (i : ℕ) (h : i ≤ j) : x 0 ≤ x i := by
      by_cases hz : i = 0
      · exact hz ▸ le_rfl
      · exact (strict _ _ (by omega) h).le
    let n (i : ℕ) := x i - x 0
    have inc (i k : ℕ) (lt : i < k) (h : k ≤ j) : n i < n k :=
      Nat.sub_lt_sub_right (low i (by omega)) (strict _ _ lt h)
    have hit (i : ℕ) (h : i ≤ j) : IsSquare (q*n i+(a+q*x 0)) := by
      unfold n
      rw [Nat.cast_sub (low i h),show q*((x i:ℤ)-x 0)+(a+q*x 0) = q*x i+a by ring]
      exact (hits i h).2
    have sf' : Squarefree (Int.gcd (a+q*x 0) q) := by rw [Int.gcd_add_mul_left_left]; exact sf
    have span := (hits j le_rfl).1
    obtain ⟨hq,ha⟩ := classify lo hi (fun k l h => ih k h l (by omega)) ex hp sf' n
      (Nat.sub_self _) inc hit (by unfold n; omega)
    have start : x 0 = 0 := by
      by_contra! hn
      have hzero := low j le_rfl
      have le := count inc hit (show n j < idx j by unfold n; omega)
      rw [ha,hq] at le
      exact (bench_le (j := j) (N := idx j) le_rfl).not_gt le
    exact ⟨hq,by simpa [start] using ha⟩

variable {j : ℕ} {q a : ℤ} {n : ℕ → ℕ}

theorem Candidate.le_span (c : Candidate j q a n) {i : ℕ} (hi : i ≤ j) :
    n i ≤ idx j := by
  rcases hi.eq_or_lt with rfl|lt
  · exact c.span
  · exact (c.inc i j lt le_rfl).le.trans c.span

/-- For the four largest records the first nine hits already satisfy
the same slope bound as the nine-hit search. -/
theorem Candidate.nine_prefix (c : Candidate j q a n) (hj : 8 ≤ j) :
    ∀ i ≤ 8, n i ≤ 12*i := by
  intro i hi
  have uj := c.hi
  have bd := idx_strict.monotone uj
  have top := c.le_span (i:=i) (by omega)
  have ht : idx 11 = 51 := by decide
  by_cases h0 : i = 0
  · simp [h0,c.zero]
  by_cases hk : 4 ≤ j-i
  · have h := c.sparse i (j-i) hk (by omega) (by omega)
    rw [Nat.add_sub_of_le (show i ≤ j by omega)] at h
    have tab : ∀ b : Fin 12, ∀ t : Fin 9, 8 ≤ b.val →
        idx b.val ≤ idx (b.val-t.val)+12*t.val := by decide +kernel
    have z : idx j ≤ idx (j-i)+12*i := tab ⟨j,by omega⟩ ⟨i,by omega⟩ hj
    have := c.span
    omega
  · omega

/-- A smaller mask uses exactly the positions through the last possible
hit. Beyond eight hits, reuse the ordinary nine-hit check verbatim. -/
def pass (row : Search.Rows) (j : ℕ) : Bool :=
  Search.walk row 22 j [0] (2^(idx j+1)-2)

def Small (row : Search.Rows) : Prop :=
  ∀ j, 4 ≤ j → j ≤ 7 → pass row j = true

/-- The arithmetic part for the eight records is separate from the
traversal. It is needed only below the indicated height. -/
def Arithmetic (row : Search.Rows) : Prop :=
  ∀ j q a n, Candidate j q a n → q ≤ (2:ℤ)^3600 →
    ∀ i k l t, i < k → k < l → l < t → t ≤ j →
      Search.ok row (n i) (n k) (n l) (n t) = true

theorem Candidate.exclude {row : Search.Rows} (c : Candidate j q a n)
    (hq : q ≤ (2:ℤ)^3600) (small : Small row) (nine : Search.check row 12 8 = true)
    (arith : Arithmetic row) : False := by
  have safe := arith j q a n c hq
  by_cases hj : 8 ≤ j
  · exact Search.check_sound c.zero
      (fun i k ik hk => c.inc i k ik (hk.trans hj)) (c.nine_prefix hj)
      (fun i k l t ik kl lt ht => safe i k l t ik kl lt (ht.trans hj)) nine
  have cap : idx j ≤ 22 := (idx_strict.monotone (show j ≤ 7 by omega)).trans (by decide)
  have bd (i) (hi : i ≤ j) : n i ≤ 22*i := by
    have := c.le_span hi
    by_cases h : i = 0
    · simp [h,c.zero]
    · omega
  have bad : pass row j = false := by
    apply Search.complete c.inc bd safe
    · simp [Nat.add_comm]
    · simp
    · intro a ha
      simp only [List.mem_singleton] at ha
      exact ⟨0,by decide,c.zero.trans ha.symm⟩
    · intro i lo hi
      have pos := c.inc 0 i lo hi
      have lt := Nat.lt_succ_of_le (c.le_span hi)
      have h : 1 < 2^(idx j+1) := by
        rw [Nat.pow_succ]
        have := Nat.two_pow_pos (idx j)
        omega
      rw [Nat.testBit_two_pow_sub_succ h]
      simp only [decide_eq_true lt,Bool.true_and,Bool.not_eq_true']
      exact Bool.eq_false_iff.mpr fun hx =>
        (show n i ≠ 0 by omega) (Nat.testBit_one_eq_true_iff_self_eq_zero.mp hx)
  rw [small j c.lo (by omega)] at bad
  contradiction

end RecordBlock
end StrongRudin
