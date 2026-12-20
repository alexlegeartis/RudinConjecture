import StrongRudin.WeightedArchimedean

/-! The largest root is the pivot. This costs a little in the first
moment bound, but removes the endpoint correction and allows a window
starting at zero. Only the other four labels are permuted. -/
namespace StrongRudin.FixedPivot
open Real Finset StrongRudin.Archimedean
noncomputable section

abbrev Pivot := {σ : Label // σ 4 = 4}

instance : Nonempty Pivot := ⟨⟨Equiv.refl _,rfl⟩⟩

def mean (n x : Fin 5 → ℝ) : ℝ :=
  fmean fun v : Pivot × Signs =>
    let z (σ : Label) (i : Fin 4) :=
      referenceRoot 2 ((n (σ 4) - n (σ (labelSlot i)):ℝ):ℂ)
    let p := firstCoords x z (v.1.val,v.2)
    twoLifts p.1 p.2

/-- Every embedding gives the fixed-pivot mean. In particular the
weighted mean over infinite places gives precisely this value. -/
theorem weighted_mean_eq {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} (D : Lifts F n x)
    (φ : ι → F →+* ℂ) (d : ι → ℕ) (hd : 0 < ∑ v, d v) :
    (∑ v, (d v:ℝ)*D.meanOn (fun σ : Pivot => σ.val) (φ v)) / (∑ v, (d v:ℝ)) =
    mean (fun i => n i) (fun i => x i) := by
  have hp : (0:ℝ) < ∑ v, (d v:ℝ) := by exact_mod_cast hd
  simp only [Lifts.meanOn_eq,← sum_mul]
  exact (div_eq_iff hp.ne').mpr (mul_comm _ _)

private theorem fmean_le {α : Type*} [Fintype α] [Nonempty α] (f : α → ℝ) {r : ℝ}
    (h : ∀ a, f a ≤ r) : fmean f ≤ r := by
  have hp : 0 < (Fintype.card α:ℝ) := by exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hp).mpr
  simpa only [sum_const,card_univ,nsmul_eq_mul,mul_comm] using
    (sum_le_sum (s:=univ) fun a _ => h a)

/-- Uniform in the pivot. The coarser bound on the first moment lets
the same two-step estimate be used without averaging over all pivots. -/
theorem mean_le (n : Fin 5 → ℝ) (hn : StrictMono n)
    (x : Fin 5 → ℝ) (hx : ∀ i, 0 < x i) (xm : Monotone x) {a q : ℝ}
    (hroot : ∀ i, (x i)^2 = a+q*n i) :
    mean n x ≤ (2*log (x 4)+log (n 4-n 0)+0.976)/4 + (3/2)*1.19 := by
  let z (σ : Label) (i : Fin 4) :=
    referenceRoot 2 ((n (σ 4) - n (σ (labelSlot i)):ℝ):ℂ)
  have hz (σ : Label) (i : Fin 4) :
      (z σ i)^2 = ((n (σ 4) - n (σ (labelSlot i)):ℝ):ℂ) :=
    referenceRoot_pow (by decide) _
  let p (v : Pivot × Signs) := firstCoords x z (v.1.val,v.2)
  let R := x 4
  let L := n 4 - n 0
  have hR : 0 < R := hx _
  have hL : 0 < L := sub_pos.mpr (hn (by decide))
  have xhi (i : Fin 5) : x i ≤ R := xm (by omega)
  have nhi (i : Fin 5) : n i ≤ n 4 := hn.monotone (by omega)
  have nlo (i : Fin 5) : n 0 ≤ n i := hn.monotone (Fin.zero_le _)
  have moment : fmean (fun v => normSquared (p v).1 (p v).2) ≤
      12*sqrt 3/5*(sqrt (5/3)*L)^2*R^4 := by
    rw [fmean_product]
    apply fmean_le
    intro σ
    let d (i : Fin 4) := n (σ.val 4) - n (σ.val (labelSlot i))
    have dl (i : Fin 4) : |d i| ≤ L := by
      unfold d L
      exact abs_sub_le_iff.mpr ⟨sub_le_sub (nhi _) (nlo _),sub_le_sub (nhi _) (nlo _)⟩
    let y (i : Fin 4) := x (σ.val (labelSlot i))
    change fmean (fun e : Signs => normSquared (initialPair y (z σ.val) e).1
        (initialPair y (z σ.val) e).2) ≤ _
    rw [initialPhase_exact_expectation]
    refine (initialPivotMoment_le (fun i => (hx _).le) (fun i => xhi _) (hz σ.val) dl).trans ?_
    apply (div_le_iff₀ (sqrt_pos.2 (by norm_num : (0:ℝ) < 3))).mpr
    have h : 3*|d 0|+|d 1|+|d 2|+|d 3| ≤ 6*L := by linarith only [dl 0,dl 1,dl 2,dl 3]
    rw [mul_pow (sqrt _),sq_sqrt (by norm_num : (0:ℝ) ≤ 5/3)]
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 2*L*R^4)).trans ?_
    apply le_of_eq
    linear_combination -4*L^2*R^4*sq_sqrt (by norm_num : (0:ℝ) ≤ 3)
  have adm (v : Pivot × Signs) :=
    actual_initialPair_admissible hn hx hroot v.1.val (z v.1.val) (hz v.1.val) v.2
  let r (v : Pivot × Signs) := referenceRoot 4 (p v).1
  let s (v : Pivot × Signs) := referenceRoot 4 (p v).2
  have hl' : 0 < sqrt (5/3)*L := by positivity
  have bound := final_arch_mean_of_initial_squared
    (fun v => (p v).1) (fun v => (p v).2) r s hR hl'
    (fun v => (adm v).1) (fun v => (adm v).2.2)
    (fun _ => referenceRoot_pow (by decide) _) (fun _ => referenceRoot_pow (by decide) _)
    (fun v t => referenceRoot 4 (lifted (r v) t).1)
    (fun v t => referenceRoot 4 (lifted (r v) t).2)
    (fun _ _ _ => referenceRoot_pow (by decide) _) (fun _ _ _ => referenceRoot_pow (by decide) _)
    moment
  refine bound.trans ?_
  rw [log_mul (by positivity) hL.ne',log_sqrt (by norm_num : (0:ℝ) ≤ 5/3),
    log_div (by norm_num) (by norm_num)]
  unfold L R
  linarith only [log_five_lt_d9,log_three_gt_d9]

def pivotLog (n : Fin 5 → ℝ) : ℝ :=
  log (n 4-n 0) + log (n 4-n 1) + log (n 4-n 2) + log (n 4-n 3)

def value (q a : ℤ) (n : Fin 5 → ℕ) : ℝ :=
  mean (fun i => n i) (fun i => sqrt ((a:ℝ) + q*(n i:ℝ)))

/-- The three still-unproved local estimates for one actual window.
R is the log of the full pivot product, so replacing its odd part by R
only weakens both required inequalities. -/
def Estimates : Prop :=
  ∀ {q a : ℤ}, 0 < q → 0 < a → IsCoprime a q → 8 ∣ q →
    ∀ n : Fin 5 → ℕ, StrictMono n → (∀ i, IsSquare (q*n i+a)) →
      let M := progressionLogRoot q a (n 4)
      let O := log (oddComplement (windowProductNat n))
      let R := pivotLog (fun i => n i)
      ∃ B G : ℝ, G + B + M + (O-R)/12 ≤ 2*value q a n - 0.7 ∧
        0.021*(M-R/2) - 3*O/8 - R/8 ≤ G ∧ -(17/4)*log 2 ≤ B

theorem value_le {q a : ℤ} (hq : 0 < q) (ha : 0 < a)
    {n : Fin 5 → ℕ} (hn : StrictMono n) :
    value q a n ≤
      (2*progressionLogRoot q a (n 4)+fiveLogSpan n+0.976)/4 + (3/2)*1.19 := by
  have aq : 0 < (a:ℝ) := by exact_mod_cast ha
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  have hp (i : Fin 5) : 0 < (a:ℝ)+q*(n i:ℝ) := by positivity
  have mono : StrictMono (fun i : Fin 5 => (n i:ℝ)) := by
    intro i j hij
    change (n i:ℝ) < (n j:ℝ)
    exact_mod_cast hn hij
  have hM : log (sqrt ((a:ℝ)+q*(n 4:ℝ))) = progressionLogRoot q a (n 4) :=
    log_sqrt (hp 4).le
  unfold value fiveLogSpan
  rw [← hM]
  apply mean_le _ mono _ (fun i => sqrt_pos.2 (hp i))
  · intro i j le
    exact sqrt_le_sqrt (add_le_add_right (mul_le_mul_of_nonneg_left (mono.monotone le) qp.le) _)
  · exact fun i => sq_sqrt (hp i).le

/-- A fixed pivot replaces the difference of root logs by four distances. -/
theorem one_window (est : Estimates) {q a : ℤ} (hq : 0 < q) (ha : 0 < a)
    (cp : IsCoprime a q) (dv : 8 ∣ q) {t : ℕ → ℕ} (ht : StrictMono t) (i : ℕ)
    (hit : ∀ j : Fin 5, IsSquare (q*t (i+j.val)+a)) :
    0.021*(log (q:ℝ)/2) ≤
      (7/24)*(windowLogV (fun j => t j) i - 5*log 2) +
      (5/24+0.0105)*pivotLog (fun j => t (i+j.val)) +
      log ((t (i+4):ℝ)-t i)/2 + 6.304 := by
  let n (j : Fin 5) := t (i+j.val)
  have hn : StrictMono n := by
    intro j k lt
    exact ht (Nat.add_lt_add_left (show j.val < k.val from lt) i)
  have lt : 1 ≤ n 4 := Nat.succ_le_of_lt (lt_of_le_of_lt (Nat.zero_le _) (hn (by decide : (0:Fin 5)<4)))
  have xlo : log (q:ℝ)/2 ≤ progressionLogRoot q a (n 4) := by
    have aq : 0 < (a:ℝ) := by exact_mod_cast ha
    have qp : 0 < (q:ℝ) := by exact_mod_cast hq
    have n4 : 1 ≤ (n 4:ℝ) := by exact_mod_cast lt
    exact div_le_div_of_nonneg_right (log_le_log qp (by nlinarith)) (by norm_num)
  have pos : 0 < windowProductNat n := windowProductNat_pos ht i
  have oddCap : log (oddComplement (windowProductNat n)) ≤
      log (windowProductNat n) - 5*log 2 := five_hit_log_odd_complement_le _ _ _ _ _ pos.ne'
  have htR : StrictMono (fun j => (t j:ℝ)) := fun _ _ h => Nat.cast_lt.mpr (ht h)
  have eq : log (windowProductNat n) = windowLogV (fun j => t j) i := by
    unfold n
    rw [windowProductNat_eq ht i,log_windowV _ htR i]
  rw [← eq]
  obtain ⟨B,G,spec,odd,dyadic⟩ := est hq ha cp dv n hn hit
  change _ ≤ (7/24)*(log (windowProductNat n) - 5*log 2) +
      (5/24+0.0105)*pivotLog (fun j => n j) + fiveLogSpan n/2 + 6.304
  linarith only [spec,odd,dyadic,oddCap,xlo,value_le hq ha hn,log_two_lt_d9]

end
end StrongRudin.FixedPivot
