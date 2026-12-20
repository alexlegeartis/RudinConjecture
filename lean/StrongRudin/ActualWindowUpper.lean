import StrongRudin.ShortWindowAverages
import StrongRudin.DyadicVandermonde
import StrongRudin.Reduction
import StrongRudin.Local

namespace StrongRudin
open Real RudinABC

/-- The integer Vandermonde product of five hit positions. -/
def windowProductNat (n : Fin 5 → ℕ) : ℕ :=
  fiveHitProduct (n 0) (n 1) (n 2) (n 3) (n 4)

noncomputable def fiveLogRootAverage (q a : ℤ) (n : Fin 5 → ℕ) : ℝ :=
  (progressionLogRoot q a (n 0) + progressionLogRoot q a (n 1) +
    progressionLogRoot q a (n 2) + progressionLogRoot q a (n 3) +
    progressionLogRoot q a (n 4)) / 5

noncomputable def fiveLogSpan (n : Fin 5 → ℕ) : ℝ := log ((n 4:ℝ) - n 0)

/-- The local analytic input only: spectral, odd, dyadic and archimedean
bounds evaluated on the actual five-hit coordinates. Positivity and the
dyadic part of the integer Vandermonde are proven, not extra inputs. -/
def FiveWindowEstimates (q a : ℤ) (n : Fin 5 → ℕ) : Prop :=
  let X := fiveLogRootAverage q a n
  let M := progressionLogRoot q a (n 4)
  let V := log (windowProductNat n)
  let O := log (oddComplement (windowProductNat n))
  let L := fiveLogSpan n
  ∃ A B G : ℝ, G + B + X + O/20 ≤ 2*A - 0.7 ∧
    0.021*(X-V/5) - (17/40)*O ≤ G ∧
    -(17/4)*log 2 ≤ B ∧
    A ≤ (2*M+L+0.72)/4 + (3/2)*1.19

private theorem cast_distance {i j : ℕ} (h : i ≤ j) :
    (((i:ℤ)-(j:ℤ)).natAbs:ℝ) = (j:ℝ)-i := by
  have le : (i:ℤ) ≤ j := by exact_mod_cast h
  have z : (((i:ℤ)-(j:ℤ)).natAbs:ℤ) = (j:ℤ)-i := by
    rw [Int.natCast_natAbs,abs_of_nonpos (sub_nonpos.mpr le),neg_sub]
  exact_mod_cast z

theorem windowProductNat_eq {t : ℕ → ℕ} (ht : StrictMono t) (k : ℕ) :
    (windowProductNat (fun j => t (k+j.val)):ℝ) = (windowV (fun j => (t j:ℝ)) k).prod := by
  let f (i j : ℕ) : ℕ := (((t (k+i):ℤ)-(t (k+j):ℤ))).natAbs
  have h (i j : ℕ) (ij : i ≤ j) : (f i j:ℝ) = (t (k+j):ℝ) - t (k+i) :=
    cast_distance (ht.monotone (Nat.add_le_add_left ij k))
  change ((f 0 1 * f 0 2 * f 0 3 * f 0 4 * f 1 2 * f 1 3 * f 1 4 * f 2 3 * f 2 4 * f 3 4 : ℕ):ℝ) = _
  push_cast
  rw [h 0 1 (by decide), h 0 2 (by decide), h 0 3 (by decide), h 0 4 (by decide),
      h 1 2 (by decide), h 1 3 (by decide), h 1 4 (by decide), h 2 3 (by decide),
      h 2 4 (by decide), h 3 4 (by decide)]
  simp only [windowV,List.prod_cons,List.prod_nil,Nat.add_zero,Nat.add_assoc, mul_one]
  ring

private theorem windowV_pos {t : ℕ → ℕ} (ht : StrictMono t) (k : ℕ) :
    0 < (windowV (fun j => (t j:ℝ)) k).prod := by
  have h (i j : ℕ) (hij : 0 < j) :
      0 < (t (k+i+j):ℝ) - t (k+i) := sub_pos.mpr (by exact_mod_cast ht (show k+i < k+i+j by omega))
  simp only [windowV,List.prod_cons,List.prod_nil]
  repeat' first | exact zero_lt_one | apply mul_pos | (apply h; decide)

theorem windowProductNat_pos {t : ℕ → ℕ} (ht : StrictMono t) (k : ℕ) :
    0 < windowProductNat (fun j => t (k+j.val)) := by
  have z := windowV_pos ht k
  rw [← windowProductNat_eq ht k] at z
  exact_mod_cast z

theorem Short.log_q_half_le_logRoot {N K : ℕ} {q a : ℤ} (s : Short N K q a)
    {n : ℕ} (hn : 1 ≤ n) :
    log (q:ℝ)/2 ≤ progressionLogRoot q a n := by
  obtain ⟨r,hr⟩ := s.start
  have haI : 0 ≤ a := hr.symm ▸ mul_self_nonneg r
  have ha : 0 ≤ (a:ℝ) := by exact_mod_cast haI
  have qpos : 0 < (q:ℝ) := by exact_mod_cast s.positive
  have hnr : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have le : (q:ℝ) ≤ a + q*(n:ℝ) := by nlinarith [mul_le_mul_of_nonneg_left hnr qpos.le]
  unfold progressionLogRoot
  linarith only [log_le_log qpos le]

theorem Short.five_window_to_local {N K : ℕ} {q a : ℤ} (h : Short N K q a)
    {t : ℕ → ℕ} (mono : StrictMono t) (start : 1 ≤ t 0) (i : ℕ)
    (contributions : FiveWindowEstimates q a (fun j => t (i+j.val))) :
    0.021*(log (q:ℝ)/2) ≤ 0.38*log (windowV (fun j => (t j:ℝ)) i).prod +
        0.5*log ((t (i+4):ℝ)-t i) +
        (progressionLogRoot q a (t (i+4)) -
          (progressionLogRoot q a (t i) + progressionLogRoot q a (t (i+1)) +
           progressionLogRoot q a (t (i+2)) + progressionLogRoot q a (t (i+3)) +
           progressionLogRoot q a (t (i+4)))/5) + 4.88 := by
  let n : Fin 5 → ℕ := fun j => t (i+j.val)
  let V := log (windowProductNat n)
  let O := log (oddComplement (windowProductNat n))
  let X := fiveLogRootAverage q a n
  let M := progressionLogRoot q a (n 4)
  let L := fiveLogSpan n
  have vpos : 0 < windowProductNat n := windowProductNat_pos mono i
  have vnonneg : 0 ≤ V := log_nonneg (by exact_mod_cast vpos)
  have oddCap : O ≤ V - 5*log 2 := five_hit_log_odd_complement_le _ _ _ _ _ vpos.ne'
  obtain ⟨A,B,G,spec,odd,dyadic,arch⟩ := contributions
  change G + B + X + O/20 ≤ 2*A-0.7 at spec
  change 0.021*(X-V/5) - (17/40)*O ≤ G at odd
  change A ≤ (2*M+L+0.72)/4 + (3/2)*1.19 at arch
  have hit : 0.021*X ≤ 0.38*V+L/2+(M-X)+4.88 :=
    five_hit X M V L (V-O) A B G
      (by linarith only [spec]) (by linarith only [odd]) dyadic
      (by linarith only [oddCap]) vnonneg arch
  have row (j : Fin 5) : log (q:ℝ)/2 ≤ progressionLogRoot q a (n j) :=
    h.log_q_half_le_logRoot (start.trans (mono.monotone (Nat.zero_le _)))
  have xlower : log (q:ℝ)/2 ≤ X := by
    unfold X fiveLogRootAverage
    linarith only [row 0,row 1,row 2,row 3,row 4]
  unfold V at hit
  rw [windowProductNat_eq mono i] at hit
  change 0.021*X ≤ 0.38*log (windowV (fun j => (t j:ℝ)) i).prod +
      log ((t (i+4):ℝ)-t i)/2 + (progressionLogRoot q a (t (i+4))-X)+4.88 at hit
  have h := (mul_le_mul_of_nonneg_left xlower (by norm_num : (0:ℝ) ≤ 0.021)).trans hit
  change _ ≤ _ + _ + (progressionLogRoot q a (t (i+4)) - X) + _
  linarith only [h]

/-- One precise remaining local certificate, uniform across primitive Short
progressions, suffices for the manuscript's (K-5)-window spectral bound. -/
def ActualFiveWindowEstimates : Prop :=
  ∀ {N K : ℕ} {q a : ℤ}, Short N K q a → 8 ∣ q →
    ∀ n : Fin 5 → ℕ, StrictMono n → 1 ≤ n 0 →
      (∀ j, n j ∈ squareIndices N q a) → FiveWindowEstimates q a n

theorem upper_of_actual_five_windows (localEstimates : ActualFiveWindowEstimates) : Upper := by
  intro N K q a short q8
  apply short.upper_from_local_windows
  intro n mono start mem i hi
  apply short.five_window_to_local mono start i
  let m : Fin 5 → ℕ := fun j => n (i+j.val)
  have mm : StrictMono m := by
    intro j k lt
    change n (i+j.val) < n (i+k.val)
    exact mono (Nat.add_lt_add_left (show j.val < k.val from lt) i)
  have m0 : 1 ≤ m 0 := start.trans (mono.monotone (Nat.zero_le _))
  have mMem (j : Fin 5) : m j ∈ squareIndices N q a := by
    apply mem
    have jlt := j.isLt
    omega
  exact localEstimates short q8 m mm m0 mMem

end StrongRudin
#print axioms StrongRudin.windowProductNat_eq
#print axioms StrongRudin.Short.five_window_to_local
#print axioms StrongRudin.upper_of_actual_five_windows
