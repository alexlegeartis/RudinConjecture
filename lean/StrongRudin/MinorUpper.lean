import StrongRudin.MinorReduction
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

namespace StrongRudin.MinorUpper
open Finset

private def dot {ι : Type} [Fintype ι] (u v : ι → ℝ) : ℝ := ∑ j, u j * v j
private theorem dot_symm {ι : Type} [Fintype ι] (u v : ι → ℝ) : dot u v = dot v u := by
  unfold dot
  exact sum_congr rfl fun j _ => mul_comm _ _
private theorem dot_nonneg {ι : Type} [Fintype ι] (u : ι → ℝ) : 0 ≤ dot u u := by
  unfold dot
  exact sum_nonneg fun j _ => mul_self_nonneg (u j)

private theorem dot_combo {ι : Type} [Fintype ι] (u v w : ι → ℝ) (a b : ℝ) :
    dot (fun j => u j + a*w j) (fun j => v j + b*w j) =
    dot u v + a*dot w v + b*dot u w + (a*b)*dot w w := by
  unfold dot
  calc
    _ = ∑ j, (u j*v j + a*(w j*v j) + b*(u j*w j) + (a*b)*(w j*w j)) :=
      sum_congr rfl fun j _ => by ring
    _ = _ := by simp only [sum_add_distrib, ← mul_sum]

private theorem ortho_rows {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.det ≠ 0) (s : Finset ι) :
    ∃ B : Matrix ι ι ℝ, B.det = A.det ∧
      (∀ i, dot (B i) (B i) ≤ dot (A i) (A i)) ∧
      (∀ i ∈ s, ∀ j, i ≠ j → dot (B i) (B j) = 0) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨A,rfl,fun _ => le_rfl,by simp⟩
  | @insert k s hk ih =>
    obtain ⟨B,hdet,hn,ho⟩ := ih
    have nz : B.det ≠ 0 := hdet ▸ hA
    have rn : B k ≠ 0 := (Matrix.linearIndependent_rows_of_det_ne_zero nz).ne_zero k
    have ep : ∃ j, B k j ≠ 0 := Function.ne_iff.mp rn
    obtain ⟨j,hj⟩ := ep
    let p : ℝ := dot (B k) (B k)
    have pp : 0 < p :=
      sum_pos' (fun j _ => mul_self_nonneg (B k j)) ⟨j,mem_univ _,mul_self_pos.mpr hj⟩
    let c : ι → ℝ := fun i => if i = k then 0 else -(dot (B i) (B k))/p
    let D : Matrix ι ι ℝ := Matrix.of fun i j => B i j + c i * B k j
    have ck : c k = 0 := if_pos rfl
    have cf {i : ι} (h : i ≠ k) : c i = -(dot (B i) (B k))/p := if_neg h
    have dd (i j : ι) : dot (D i) (D j) =
        dot (B i) (B j) + c i*dot (B k) (B j) + c j*dot (B i) (B k) + (c i*c j)*p :=
      dot_combo (B i) (B j) (B k) (c i) (c j)
    refine ⟨D,(Matrix.det_eq_of_forall_row_eq_smul_add_const c k ck (fun _ _ => rfl)).trans hdet,?_,?_⟩
    · intro i
      refine le_trans ?_ (hn i)
      rw [dd]
      by_cases hi : i = k
      · subst i
        simp [ck]
      · rw [cf hi, dot_symm (B k) (B i)]
        have eq : dot (B i) (B i) + (-dot (B i) (B k)/p) * dot (B i) (B k) +
             (-dot (B i) (B k)/p)*dot (B i) (B k) +
             ((-dot (B i) (B k)/p)*(-dot (B i) (B k)/p))*p =
             dot (B i) (B i) - (dot (B i) (B k))^2/p := by
          field_simp
          ring
        rw [eq]
        exact sub_le_self _ (div_nonneg (sq_nonneg _) pp.le)
    · intro i hi j hij
      rcases mem_insert.mp hi with rfl | hi
      · rw [dd,ck,cf hij.symm]
        simp only [zero_mul,add_zero]
        change dot (B i) (B j) + (-dot (B j) (B i)/p)*p = 0
        rw [div_mul_cancel₀ _ pp.ne', dot_symm (B i) (B j)]
        ring
      · have hk' : i ≠ k := fun he => hk (he ▸ hi)
        have h0 := ho i hi k hk'
        have c0 : c i = 0 := by rw [cf hk',h0,neg_zero,zero_div]
        rw [dd,c0,ho i hi j hij,h0]
        ring

/-- Hadamard's inequality in a squared form suitable for exact sums of squares. -/
theorem hadamard_sq {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ) :
    |A.det|^2 ≤ ∏ i, ∑ j, (A i j)^2 := by
  classical
  by_cases hz : A.det = 0
  · rw [hz,abs_zero,zero_pow (by decide : (2:ℕ) ≠ 0)]
    exact prod_nonneg fun i _ => sum_nonneg fun j _ => sq_nonneg _
  obtain ⟨B,hd,hn,ho⟩ := ortho_rows A hz univ
  have g : B * B.transpose = Matrix.diagonal (fun i => dot (B i) (B i)) := by
    ext i j
    rw [Matrix.mul_apply]
    change dot (B i) (B j) = Matrix.diagonal (fun i => dot (B i) (B i)) i j
    by_cases h : i = j
    · subst j
      simp
    · rw [ho i (mem_univ _) j h,Matrix.diagonal_apply_ne _ h]
  have gg := congrArg Matrix.det g
  rw [Matrix.det_mul,Matrix.det_transpose,Matrix.det_diagonal,← pow_two,hd] at gg
  rw [sq_abs,gg]
  simpa only [dot,pow_two] using (Finset.prod_le_prod (fun i _ => dot_nonneg (B i)) (fun i _ => hn i))

end StrongRudin.MinorUpper
namespace StrongRudin.RootData
open Finset Real
variable {K : ℕ} {a q : ℤ} (d : RootData K q a)

private theorem gram_total_nonneg : 0 ≤ ∑ i, ∑ j, d.gram i j := by
  have eq : (∑ i, ∑ j, d.gram i j) =
      ∑ p ∈ d.Q.primeFactors, d.weight p * (∑ i, d.column p i)^2 := by
    unfold gram
    simp_rw [sum_comm (s := (univ : Finset (Fin K))) (t := d.Q.primeFactors)]
    refine sum_congr rfl fun p _ => ?_
    calc
      _ = ∑ i, ∑ j, d.column p j * (d.weight p * d.column p i) := by
        refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
        ring
      _ = _ := by
        simp only [← sum_mul, ← mul_sum, pow_two]
        ring
  rw [eq]
  refine sum_nonneg fun p hp => mul_nonneg ?_ (sq_nonneg _)
  exact log_nonneg (by exact_mod_cast d.block_pos hp)

noncomputable def rootEnvelope (K : ℕ) (q a : ℤ) : ℝ :=
  √(q:ℝ) * √(height (q:=q) (a:=a) + radius K)

include d in
theorem rootEnvelope_pos (hk : 0 < K) : 0 < rootEnvelope K q a := by
  have hy : 0 < radius K := by unfold radius; positivity
  exact mul_pos (sqrt_pos.2 d.step_pos) (sqrt_pos.2 (add_pos_of_nonneg_of_pos d.height_nonneg hy))

theorem root_le_envelope (i : Fin K) : (d.x i:ℝ) ≤ rootEnvelope K q a := by
  rw [rootEnvelope,mul_comm]
  exact (div_le_iff₀ (sqrt_pos.2 d.step_pos)).mp (d.root_range i).2

include d in
theorem log_rootEnvelope_le (hk : 2 ≤ K) :
    Real.log (rootEnvelope K q a) ≤ log (radius K) +
      (K:ℝ)*log (q:ℝ)/(2*((K:ℝ)-1)) := by
  have kp : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have k1 : (0:ℝ) < (K:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < K by omega))
  have hy : 0 < radius K := by unfold radius; positivity
  let B := height (q:=q) (a:=a) + radius K
  have hp : 0 < B := add_pos_of_nonneg_of_pos d.height_nonneg hy
  let D := log (2*radius K) - shift K q a
  have off (i j : Fin K) (hij : i ≠ j) : d.gram i j ≤ D := by
    have hh := (abs_le.mp (d.centered (by omega) hij)).2
    dsimp [D]
    linarith
  have rows (i : Fin K) : (∑ j, d.gram i j) ≤ log d.Q + ((K:ℝ)-1)*D := by
    have u := Finset.sum_erase_add (s := (univ : Finset (Fin K)))
      (f := d.gram i) (mem_univ i)
    rw [← u, d.gram_diag]
    have h := Finset.sum_le_sum (s := (univ : Finset (Fin K)).erase i)
      (fun j hj => off i j (Finset.ne_of_mem_erase hj).symm)
    rw [sum_const, nsmul_eq_mul,card_erase_of_mem (mem_univ i), card_univ,Fintype.card_fin,
      Nat.cast_sub (show 1 ≤ K by omega),Nat.cast_one] at h
    linarith
  have sim := d.gram_total_nonneg.trans (sum_le_sum (s := (univ : Finset (Fin K))) (fun i _ => rows i))
  rw [sum_const,nsmul_eq_mul,card_univ,Fintype.card_fin] at sim
  have h0 := nonneg_of_mul_nonneg_right sim kp
  have de : D = 2*log (radius K) - log B := by
    dsimp [D,shift,B]
    rw [log_div (by positivity) hy.ne', log_mul (by norm_num) hp.ne',
      log_mul (by norm_num) hy.ne']
    ring
  rw [de] at h0
  have qQ : (d.Q:ℝ) ≤ q := by
    have hh : (q:ℝ) = 4*(d.Q:ℝ) := by exact_mod_cast d.step
    have hq : (0:ℝ) < d.Q := by exact_mod_cast d.positive
    linarith
  have qPos : (0:ℝ) < d.Q := by exact_mod_cast d.positive
  have hlog := log_le_log qPos qQ
  rw [rootEnvelope,log_mul (sqrt_pos.2 d.step_pos).ne' (sqrt_pos.2 hp).ne',
    log_sqrt d.step_pos.le,log_sqrt hp.le]
  change log (q:ℝ)/2 + log B/2 ≤ _
  have he : (log (q:ℝ)/2 + log B/2)-log (radius K) ≤
      (K:ℝ)*log (q:ℝ)/(2*((K:ℝ)-1)) := by
    apply (le_div_iff₀ (show 0<2*((K:ℝ)-1) by positivity)).mpr
    nlinarith only [h0,hlog]
  linarith

end StrongRudin.RootData
namespace StrongRudin.RootData
open Finset Real
variable {K : ℕ} {a q : ℤ} (d : RootData K q a)

/-- The upper bound in MinorEstimates for the transposed integer minor. -/
theorem minor_hadamard_upper (hk : 249 ≤ K) (S : Finset ℕ) (hc : S.card = K-11)
    (f : Index S → Fin K) (nz : (d.minor S f).det ≠ 0) :
    Real.log |((d.minor S f).det : ℝ)| ≤ hadamardBound K (Real.log q) := by
  classical
  let A : Matrix (Index S) (Index S) ℝ := (d.minor S f).map (Int.castRingHom ℝ)
  let X := rootEnvelope K q a
  let Y := radius K
  have kpos : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
  have xpos : 0 < X := d.rootEnvelope_pos (by omega)
  have ypos : 0 < Y := by dsimp [Y,radius]; positivity
  let w : Index S → ℝ := Sum.elim (fun i : Fin 6 => (K:ℝ)*X^2*(Y^i.val)^2) (fun _ => K)
  have wp (i : Index S) : 0 < w i := by
    cases i <;> simp only [w,Sum.elim_inl,Sum.elim_inr] <;> positivity
  have rowBound (i : Index S) : (∑ j, (A i j)^2) ≤ w i := by
    have card : (Fintype.card (Index S):ℝ) ≤ K := by
      exact_mod_cast ((minor_order hk hc).trans_le (Nat.sub_le K 5))
    cases i with
    | inl i =>
      have each (j : Index S) : (A (Sum.inl i) j)^2 ≤ X^2*(Y^i.val)^2 := by
        have nx : (0:ℝ) ≤ d.x (f j) := by exact_mod_cast (d.pos (f j)).le
        have ni : (d.n (f j):ℝ) ≤ Y := by
          have h : (8:ℝ)*(d.n (f j):ℝ) ≤ 3*(K:ℝ)^2 := by exact_mod_cast d.bound (f j)
          dsimp [Y,radius]
          linarith
        have px := d.root_le_envelope (f j)
        have py : (d.n (f j):ℝ)^i.val ≤ Y^i.val := pow_le_pow_left₀ (by positivity) ni _
        have hh := mul_le_mul px py (show 0 ≤ (d.n (f j):ℝ)^i.val by positivity) xpos.le
        have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (d.x (f j):ℝ)*(d.n (f j):ℝ)^i.val) hh 2
        simpa [A,minor,entry,mul_pow] using hs
      calc
        _ ≤ ∑ j : Index S, X^2*(Y^i.val)^2 := sum_le_sum fun j _ => each j
        _ = (Fintype.card (Index S):ℝ)*(X^2*(Y^i.val)^2) := by simp
        _ ≤ w (Sum.inl i) := by
          change _ ≤ (K:ℝ)*X^2*(Y^i.val)^2
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_right card (by positivity)
    | inr i =>
      have each (j : Index S) : (A (Sum.inr i) j)^2 = 1 := by
        rcases d.sign_cases i.val (f j) with hh|hh <;> norm_num [A,minor,entry,hh]
      simpa only [each,sum_const,nsmul_eq_mul,mul_one,w,Sum.elim_inr,card_univ] using card
  have bound := (StrongRudin.MinorUpper.hadamard_sq A).trans
    (Finset.prod_le_prod (fun i _ => sum_nonneg fun j _ => sq_nonneg (A i j)) (fun i _ => rowBound i))
  have detCast : A.det = ((d.minor S f).det:ℝ) := ((Int.castRingHom ℝ).map_det (d.minor S f)).symm
  have nzA : A.det ≠ 0 := by rw [detCast]; exact_mod_cast nz
  have hlog := log_le_log (sq_pos_of_pos (abs_pos.mpr nzA)) bound
  rw [log_pow, log_prod (fun i _ => (wp i).ne')] at hlog
  have hleft (i : Fin 6) : log (w (Sum.inl i)) =
      log K + 2*log X + 2*(i.val:ℝ)*log Y := by
    change log ((K:ℝ)*X^2*(Y^i.val)^2) = _
    rw [log_mul (by positivity) (by positivity), log_mul kpos.ne' (by positivity),log_pow,
      log_pow,log_pow]
    ring
  have hpoly : (∑ i : Fin 6, log (w (Sum.inl i))) = 6*log K + 12*log X + 30*log Y := by
    simp_rw [hleft]
    norm_num [Fin.sum_univ_succ,Fin.val_succ]
    ring
  rw [Fintype.sum_sum_type,hpoly] at hlog
  have hright : (∑ i : S, log (w (Sum.inr i))) = (S.card:ℝ)*log K := by
    simp [w]
  rw [hright,detCast] at hlog
  have cs : (S.card:ℝ)+6 ≤ K := by exact_mod_cast (show S.card+6 ≤ K by omega)
  have hcLog := mul_le_mul_of_nonneg_right cs (log_nonneg (show (1:ℝ) ≤ K by exact_mod_cast (show 1 ≤ K by omega)))
  have hroot := d.log_rootEnvelope_le (by omega : 2 ≤ K)
  change log X ≤ log Y + _ at hroot
  have hden : 0 < (K:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < K by omega))
  have hconvert : 6*((K:ℝ)*log (q:ℝ)/(2*((K:ℝ)-1))) =
      3*(K:ℝ)*log (q:ℝ)/((K:ℝ)-1) := by
    field_simp [hden.ne']
    ring
  have hR : 6*log X ≤ 6*log Y + 3*(K:ℝ)*log (q:ℝ)/((K:ℝ)-1) := by
    calc
      _ ≤ 6 * (log Y + (K:ℝ)*log (q:ℝ)/(2*((K:ℝ)-1))) :=
        mul_le_mul_of_nonneg_left hroot (by norm_num)
      _ = _ := by rw [mul_add,hconvert]
  have hsteps : 2*log |((d.minor S f).det:ℝ)| ≤
      (K:ℝ)*log K + 42*log Y + 2*(3*(K:ℝ)*log (q:ℝ)/((K:ℝ)-1)) := by
    have hlog' : 2*log |((d.minor S f).det:ℝ)| ≤
        ((S.card:ℝ)+6)*log K+12*log X+30*log Y := by
      convert hlog using 1 <;> push_cast <;> ring
    have hax : 12*log X ≤ 12*log Y + 2*(3*(K:ℝ)*log (q:ℝ)/((K:ℝ)-1)) := by
      linarith only [hR]
    linarith only [hlog',hcLog,hax]
  calc
    _ ≤ ((K:ℝ)*log K + 42*log Y + 2*(3*(K:ℝ)*log (q:ℝ)/((K:ℝ)-1)))/2 := by
      exact (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr (by simpa only [mul_comm] using hsteps)
    _ = _ := by unfold hadamardBound; change _ = (K:ℝ)/2*log K + 21*log Y + _; ring

end StrongRudin.RootData
