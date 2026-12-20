import StrongRudin.FixedPivot
import StrongRudin.RecordBlocks

/-! Fixed-pivot averaging, including the first hit. The same estimate gives
the smaller height cap needed when only five hits are available. -/
namespace StrongRudin.FixedPivot
open Finset Real RudinABC

theorem sum_pivot_log {x : ℕ → ℝ} (hx : StrictMono x) {m : ℕ} {U : ℝ}
    (hu : 0 < U) (span : x (m+3)-x 0 ≤ (m:ℝ)*U/4) :
    (∑ i ∈ range m, pivotLog (fun j => x (i+j.val))) ≤
      (m:ℝ)*(4*log U-2.367) := by
  have h₁ := offset_log_positions_le x hx (j:=1) (r:=3) (by decide) (by decide) hu span
  have h₂ := offset_log_positions_le x hx (j:=2) (r:=2) (by decide) (by decide) hu span
  have h₃ := offset_log_positions_le x hx (j:=3) (r:=1) (by decide) (by decide) hu span
  have h₄ := offset_log_positions_le x hx (j:=4) (r:=0) (by decide) (by decide) hu span
  have hr (c : ℝ) (hc : 0 < c) :
      log (c*U/4) = log U + log c - 2*log 2 := by
    rw [log_div (mul_pos hc hu).ne' (by norm_num), log_mul hc.ne' hu.ne',
      show (4:ℝ)=2^2 by norm_num,log_pow]
    ring
  simp only [Nat.cast_one,Nat.cast_ofNat,Nat.add_assoc,Nat.add_zero] at h₁ h₂ h₃ h₄
  rw [hr 1 (by norm_num),log_one] at h₁
  rw [hr 2 (by norm_num)] at h₂
  rw [hr 3 (by norm_num)] at h₃
  rw [show (4:ℝ)*U/4=U by ring] at h₄
  have hh : 2.367 ≤ 5*log 2 - log 3 := by linarith only [log_two_gt_d9,log_three_lt_d9]
  simp only [pivotLog,sum_add_distrib,Fin.val_zero,Nat.add_zero]
  linarith! only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α:=ℝ) m)]

theorem average (est : Estimates) {q a : ℤ} (hq : 0 < q) (ha : 0 < a)
    (cp : IsCoprime a q) (dv : 8 ∣ q) {t : ℕ → ℕ} (ht : StrictMono t)
    {m : ℕ} (hm : 0 < m) {U : ℝ} (hu : 0 < U)
    (span : (t (m+3):ℝ)-t 0 ≤ (m:ℝ)*U/4)
    (hit : ∀ i ≤ m+3, IsSquare (q*t i+a)) :
    0.021*(log (q:ℝ)/2) ≤ 4.292*log U + 2.388 := by
  let x (i : ℕ) := (t i:ℝ)
  have hx : StrictMono x := fun _ _ h => Nat.cast_lt.mpr (ht h)
  have hv := sum_windowLogV_upper x hx hu span
  have hr := sum_pivot_log hx hu span
  have hl := offset_log_positions_le x hx (j:=4) (r:=0) (by decide) (by decide) hu span
  simp only [Nat.add_zero,Nat.cast_ofNat,show (4:ℝ)*U/4=U by ring] at hl
  have hs := sum_le_sum (s:=range m) (fun i hi =>
    one_window est hq ha cp dv ht i (fun j => hit _ (by
      have := mem_range.mp hi
      have := j.isLt
      omega)))
  simp only [sum_add_distrib,← mul_sum,sum_sub_distrib,sum_const,card_range,
    nsmul_eq_mul,div_eq_mul_inv,← sum_mul] at hs
  have hmp : 0 < (m:ℝ) := by exact_mod_cast hm
  have h2 : 0.6931 < log 2 := by linarith only [log_two_gt_d9]
  apply (mul_le_mul_iff_right₀ hmp).mp
  unfold x at hv hr hl
  linarith only [hv,hr,hl,hs,hmp,mul_lt_mul_of_pos_left h2 hmp]

theorem envelope {K W : ℝ} (hk : 5 ≤ K)
    (h : 0.021*(W/2) ≤ 4.292*log (3*K^2/(2*(K-4))) + 2.388) :
    3*W < 32*max K 249 := by
  have hp : 0 < K := by linarith
  have hkp : 0 < K - 4 := by linarith
  have hu : 3*K^2/(2*(K-4)) ≤ 380*(max K 249)/249 := by
    apply (div_le_iff₀ (by positivity)).mpr
    rcases le_total K 249 with he | he
    · rw [max_eq_right he]
      nlinarith [mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr he)]
    · rw [max_eq_left he]
      nlinarith [mul_nonneg hp.le (sub_nonneg.mpr he)]
  have hc : log 384 < 5.951 := by
    rw [show (384:ℝ) = 3*2^7 by norm_num,log_mul (by norm_num) (by norm_num),log_pow]
    norm_num
    linarith only [log_two_lt_d9,log_three_lt_d9]
  have tangent := log_le_sub_one_of_pos (by positivity : 0 < (3*K^2/(2*(K-4)))/384)
  rw [log_div (by positivity) (by norm_num)] at tangent
  linarith only [hu,hc,h,tangent,le_max_right K (249:ℝ)]


theorem start_positive {a q : ℤ} (sq : IsSquare a) (cp : IsCoprime a q)
    (dv : 8 ∣ q) : 0 < a := by
  have nonneg : 0 ≤ a := by obtain ⟨x,rfl⟩ := sq; exact mul_self_nonneg _
  by_contra! h
  have e : a = 0 := by omega
  obtain ⟨u,v,he⟩ := cp
  rw [e,mul_zero,zero_add] at he
  have bad : (8:ℤ) ∣ 1 := he ▸ dvd_mul_of_dvd_right dv v
  norm_num at bad

/-- The K−4 windows include the leading hit at position zero. -/
theorem gap (est : Estimates) {N K : ℕ} {q a : ℤ} (h : Short N K q a) :
    3*log (q:ℝ) < 32*max (K:ℝ) 249 := by
  have hk := h.many
  have hp := start_positive h.start h.primitive h.eight
  obtain ⟨n,hn,n0,mem⟩ := h.window_positions
  let t : ℕ → ℕ := fun i => if i = 0 then 0 else n (i-1)
  have ht : StrictMono t := by
    intro i j lt
    have jp : j ≠ 0 := by omega
    simp only [t,if_neg jp]
    split
    · exact n0.trans (hn.monotone (Nat.zero_le _))
    · exact hn (by omega)
  have hit (i : ℕ) (hi : i ≤ K-4+3) : t i ∈ squareIndices N q a := by
    simp only [t]
    split
    · exact (mem_squareIndices ..).mpr ⟨by have := h.long; omega,by simpa using h.start⟩
    · exact mem _ (by omega)
  have hm : 0 < K-4 := by omega
  have hkR : (5:ℝ) ≤ K := by exact_mod_cast (show 5 ≤ K by omega)
  have cast : ((K-4:ℕ):ℝ) = (K:ℝ)-4 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hkp : 0 < (K:ℝ)-4 := by linarith
  have span : (t (K-4+3):ℝ)-t 0 ≤ ((K-4:ℕ):ℝ)*(3*(K:ℝ)^2/(2*((K:ℝ)-4)))/4 := by
    have he : (t (K-4+3):ℝ) ≤ ((N-1:ℕ):ℝ) := by
      have := ((mem_squareIndices ..).mp (hit _ le_rfl)).1
      exact_mod_cast (show t (K-4+3) ≤ N-1 by omega)
    rw [cast,show ((K:ℝ)-4)*(3*(K:ℝ)^2/(2*((K:ℝ)-4)))/4 = 3*(K:ℝ)^2/8 by
      field_simp; ring]
    exact (sub_le_self _ (Nat.cast_nonneg _)).trans (he.trans h.span_lt_y.le)
  exact envelope hkR (average est h.positive hp h.primitive h.eight ht hm
    (by have : (0:ℝ) < K := by linarith
        positivity) span (fun i hi => ((mem_squareIndices ..).mp (hit i hi)).2))

/-- The first five hits of any record up to length 52 have span at most 51.
A single window already gives the sharper bit bound required by the table. -/
theorem record_cap (est : Estimates) {j : ℕ} {q a : ℤ} {n : ℕ → ℕ}
    (c : RecordBlock.Candidate j q a n) : q ≤ (2:ℤ)^3600 := by
  have lo := c.lo
  have sq : IsSquare a := by simpa [c.zero] using c.hit 0 (Nat.zero_le _)
  have hp := start_positive sq c.primitive c.eight
  let t (i : ℕ) := if i ≤ 4 then n i else n 4 + i
  have ht : StrictMono t := by
    intro i k lt
    by_cases hi : i ≤ 4 <;> by_cases hk : k ≤ 4 <;> simp only [t,hi,hk,↓reduceIte]
    · exact c.inc _ _ lt (by omega)
    · have le : n i ≤ n 4 := by
        rcases hi.eq_or_lt with rfl|lt'
        · exact le_rfl
        · exact (c.inc _ _ lt' lo).le
      omega
    · omega
    · omega
  have sp : n 4 ≤ 51 := (c.le_span lo).trans ((idx_strict.monotone c.hi).trans (by decide))
  have h := average est c.positive hp c.primitive c.eight ht (m:=1) (by decide) (U:=256)
    (by norm_num) (by
      norm_num [t,c.zero]
      have hsp : (n 4:ℝ) ≤ 51 := by exact_mod_cast sp
      linarith) (fun i hi => by simpa [t,show i ≤ 4 by omega] using c.hit i (by omega))
  by_contra! bad
  have cast (b : ℕ) (h : (2:ℤ)^b < q) : (2:ℝ)^b < (q:ℝ) := by exact_mod_cast h
  have hh := log_lt_log (by positivity : (0:ℝ)<2^3600) (cast 3600 bad)
  rw [log_pow] at hh
  rw [show (256:ℝ)=2^8 by norm_num,log_pow] at h
  norm_num at hh h
  linarith only [hh,h,log_two_gt_d9]

end StrongRudin.FixedPivot

namespace StrongRudin

/-- One row function serves the four short masks and the full nine-hit
walk. Both uses of the arithmetic data remain explicit. -/
def SmallCertificate : Prop :=
  ∃ row : Search.Rows, Search.check row 12 8 = true ∧ RecordBlock.Small row ∧
    Arithmetic 8 12 row ∧ RecordBlock.Arithmetic row

theorem SmallCertificate.early (h : SmallCertificate) : Certificate 8 12 := by
  obtain ⟨row,nine,_,arith,_⟩ := h
  exact ⟨row,nine,arith⟩

theorem SmallCertificate.records (h : SmallCertificate) (est : FixedPivot.Estimates) :
    EightRecords := by
  obtain ⟨row,nine,small,_,arith⟩ := h
  apply RecordBlock.eightRecords_iff_exclusion.mpr
  intro j q a n c
  exact c.exclude (FixedPivot.record_cap est c) small nine arith

end StrongRudin
