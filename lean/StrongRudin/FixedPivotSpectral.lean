import StrongRudin.FixedPivot

namespace StrongRudin.FixedPivot
open Finset StrongRudin.Archimedean

/-- J is the sum of the weighted dyadic and archimedean logarithms of
a field element. Its analytic construction has just these algebraic laws. -/
structure MixedLog (F : Type*) [Field F] where
  value : F → ℝ
  mul : ∀ {a b : F}, a ≠ 0 → b ≠ 0 → value (a*b) = value a+value b
  neg : ∀ {a : F}, a ≠ 0 → value (-a) = value a
  two : value (2:F) = 0

variable {F : Type*} [Field F]

namespace MixedLog
variable (J : MixedLog F)

theorem prod_four {a b c d : F} (nz : a*b*c*d ≠ 0) :
    J.value (a*b*c*d) = J.value a+J.value b+J.value c+J.value d := by
  obtain ⟨abc,nd⟩ := mul_ne_zero_iff.mp nz
  obtain ⟨ab,nc⟩ := mul_ne_zero_iff.mp abc
  obtain ⟨na,nb⟩ := mul_ne_zero_iff.mp ab
  rw [J.mul abc nd,J.mul ab nc,J.mul na nb]

theorem sq {a : F} (ha : a ≠ 0) : J.value (a^2) = 2*J.value a := by
  rw [pow_two,J.mul ha ha]
  ring

theorem four [CharZero F] : J.value ((2:F)^4) = 0 := by
  have h : (2:F) ≠ 0 := by norm_num
  rw [show (4:ℕ)=2*2 by decide,pow_mul,J.sq (pow_ne_zero 2 h),J.sq h,J.two,mul_zero,mul_zero]

end MixedLog

private theorem step_third_field (r s : F) :
    (stepPair r s).2-(stepPair r s).1 = -(r-s)^2 := by unfold stepPair; dsimp; ring

private theorem branch_prod_second {j : F} (hj : j^2 = -1) (r s : F) :
    (stepPair r s).2 * (stepPair r (-s)).2 *
      (stepPair r (j*s)).2 * (stepPair r (-(j*s))).2 = (r^4-s^4)^2 := by
  simp only [stepPair]
  have base : (r+s)*(r-s)*(r+j*s)*(r-j*s) = r^4-s^4 := by
    calc
      _ = r^4 - r^2*s^2 - j^2*r^2*s^2 + j^2*s^4 := by ring
      _ = _ := by rw [hj]; ring
  rw [← base]; ring

private theorem branch_prod_first {j : F} (hj : j^2 = -1) (r s : F) :
    (stepPair r s).1 * (stepPair r (-s)).1 *
      (stepPair r (j*s)).1 * (stepPair r (-(j*s))).1 = 2^4*(r^4-s^4)^2 := by
  simp only [stepPair,neg_sq,mul_pow,hj]
  ring

private theorem branch_prod_third {j : F} (hj : j^2 = -1) (r s : F) :
    (-(r-s)^2) * (-(r-(-s))^2) *
      (-(r-j*s)^2) * (-(r-(-(j*s)))^2) = (r^4-s^4)^2 := by
  rw [← branch_prod_second hj r s]
  simp only [stepPair]
  ring

/-- A single genuine four-branch phase average halves the mixed-log
contribution, identically for all three coordinates. -/
theorem mixed_log_one_step [CharZero F] (J : MixedLog F) {j a b r s : F}
    (hj : j^2 = -1) (ab : a ≠ b) (hr : r^4=a) (hs : s^4=b) :
    phases j (fun t => J.value (stepPair r t).1) s = J.value (b-a)/2 ∧
    phases j (fun t => J.value (stepPair r t).2) s = J.value (b-a)/2 ∧
    phases j (fun t => J.value ((stepPair r t).2-(stepPair r t).1)) s = J.value (b-a)/2 := by
  have d : a-b ≠ 0 := sub_ne_zero.mpr ab
  have pd : (a-b)^2 ≠ 0 := pow_ne_zero _ d
  have two : (2:F) ≠ 0 := by norm_num
  have log_diff : J.value (a-b) = J.value (b-a) := by
    rw [← neg_sub, J.neg (sub_ne_zero.mpr ab.symm)]
  have first := branch_prod_first hj r s
  have second := branch_prod_second hj r s
  have third := branch_prod_third hj r s
  rw [hr,hs] at first second third
  have L₁ := J.prod_four (first ▸ mul_ne_zero (pow_ne_zero 4 two) pd)
  have L₂ := J.prod_four (second ▸ pd)
  have L₃ := J.prod_four (third ▸ pd)
  rw [first,J.mul (pow_ne_zero 4 two) pd,J.four,zero_add,J.sq d,log_diff] at L₁
  rw [second,J.sq d,log_diff] at L₂
  rw [third,J.sq d,log_diff] at L₃
  simp only [phases,step_third_field]
  exact ⟨by linarith only [L₁],by linarith only [L₂],by linarith only [L₃]⟩

end StrongRudin.FixedPivot
#print axioms StrongRudin.FixedPivot.mixed_log_one_step
namespace StrongRudin.FixedPivot
open Finset StrongRudin.Archimedean

variable {F : Type*} [Field F] [CharZero F]

def signedRoot (x : Fin 5 → ℤ) (σ : Label) (e : Signs) (i : Fin 4) : F :=
  if e i then (x (σ (labelSlot i)):F) else -(x (σ (labelSlot i)):F)

def actualMinor (x : Fin 5 → ℤ) (σ : Label) (z : Fin 4 → F) (e : Signs) (i j : Fin 4) : F :=
  signedRoot x σ e i * z j - signedRoot x σ e j * z i

def plusMinor (x : Fin 5 → ℤ) (σ : Label) (z : Fin 4 → F) (e : Signs) (i j : Fin 4) : F :=
  signedRoot x σ e i * z j + signedRoot x σ e j * z i

omit [CharZero F] in
theorem pair_third_field (x : Fin 5 → ℤ) (z : Label → Fin 4 → F) (σ : Label) (e : Signs) :
    (fieldPair x z (σ,e)).2-(fieldPair x z (σ,e)).1 =
      actualMinor x σ (z σ) e 0 3 * actualMinor x σ (z σ) e 1 2 := by
  unfold fieldPair actualMinor signedRoot
  dsimp only
  ring

theorem pivot_minor_pair {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} {q a : ℤ}
    (hroot : ∀ i, (x i)^2 = a+q*n i)
    (σ : Label) (z : Fin 4 → F)
    (hz : ∀ i, (z i)^2 = (n (σ 4):F)-n (σ (labelSlot i))) (e : Signs) (i j : Fin 4) :
    actualMinor x σ z e i j * plusMinor x σ z e i j =
      (x (σ 4):F)^2*((n (σ (labelSlot i)):F)-n (σ (labelSlot j))) := by
  have hs (i : Fin 4) :
      (signedRoot x σ e i : F)^2 = (x (σ 4):F)^2-(q:F)*((n (σ 4):F)-n (σ (labelSlot i))) := by
    have root (i : Fin 5) : (x i:F)^2 = (a:F)+(q:F)*(n i:F) := by exact_mod_cast hroot i
    unfold signedRoot
    split_ifs <;> simp only [neg_sq,root] <;> ring
  unfold actualMinor plusMinor
  calc
    _ = (signedRoot x σ e i : F)^2*(z j)^2-(signedRoot x σ e j : F)^2*(z i)^2 := by ring
    _ = _ := by rw [hs i,hs j,hz i,hz j]; ring

private theorem slot_injective : Function.Injective labelSlot := by
  intro i j h
  exact Fin.ext (congrArg (fun k : Fin 5 => k.val) h)

theorem actual_minor_nonzero {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0 < x i) (hroot : ∀ i, (x i)^2 = a+q*n i)
    (σ : Label) (z : Fin 4 → F)
    (hz : ∀ i, (z i)^2 = (n (σ 4):F)-n (σ (labelSlot i))) (e : Signs)
    {i j : Fin 4} (ij : i ≠ j) :
    actualMinor x σ z e i j ≠ 0 ∧ plusMinor x σ z e i j ≠ 0 := by
  have pp : (x (σ 4):F) ≠ 0 := by exact_mod_cast (hx (σ 4)).ne'
  have zz : (n (σ (labelSlot i)):F)-n (σ (labelSlot j)) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have eq : n (σ (labelSlot i)) = n (σ (labelSlot j)) := by exact_mod_cast h
    exact ij (slot_injective (σ.injective (hn.injective eq)))
  apply mul_ne_zero_iff.mp
  rw [pivot_minor_pair hroot σ z hz]
  exact mul_ne_zero (pow_ne_zero 2 pp) zz

private def flipAt (i : Fin 4) (e : Signs) : Signs :=
  Function.update e i (!(e i))

private theorem flipAt_invol (i : Fin 4) : Function.Involutive (flipAt i) := by
  intro e
  funext j
  by_cases h : j=i
  · subst j; simp [flipAt]
  · simp [flipAt,Function.update_of_ne h]

omit [CharZero F] in
private theorem actual_flip_plus (x : Fin 5 → ℤ) (σ : Label) (z : Fin 4 → F)
    (e : Signs) {i j : Fin 4} (ij : i ≠ j) :
    actualMinor x σ z (flipAt j e) i j = plusMinor x σ z e i j := by
  unfold actualMinor plusMinor signedRoot
  have one : (flipAt j e) i = e i := by simp [flipAt,Function.update_of_ne ij]
  have two : (flipAt j e) j = !(e j) := by simp [flipAt]
  rw [one,two]
  cases e j <;> simp [sub_eq_add_neg]

/-- Exact sign expectation of a true minor. Positive pivot roots make
both factors nonzero, and flipping only one sign swaps the factors. -/
theorem actualMinor_sign_mean (J : MixedLog F)
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0 < x i) (hroot : ∀ i, (x i)^2 = a+q*n i)
    (σ : Label) (z : Fin 4 → F)
    (hz : ∀ i, (z i)^2 = (n (σ 4):F)-n (σ (labelSlot i)))
    {i j : Fin 4} (ij : i ≠ j) :
    fmean (fun e : Signs => J.value (actualMinor x σ z e i j)) =
      J.value (x (σ 4):F)+J.value ((n (σ (labelSlot i)):F)-n (σ (labelSlot j)))/2 := by
  have same : (∑ e : Signs, J.value (actualMinor x σ z e i j)) =
      ∑ e : Signs, J.value (plusMinor x σ z e i j) := by
    apply Fintype.sum_equiv (Function.Involutive.toPerm (flipAt j) (flipAt_invol j))
    intro e
    change J.value (actualMinor x σ z e i j) =
      J.value (plusMinor x σ z (flipAt j e) i j)
    rw [← actual_flip_plus _ _ _ _ ij,flipAt_invol]
  have row (e : Signs) :
      J.value (actualMinor x σ z e i j)+J.value (plusMinor x σ z e i j) =
      2*J.value (x (σ 4):F)+J.value ((n (σ (labelSlot i)):F)-n (σ (labelSlot j))) := by
    obtain ⟨h₀,h₁⟩ := actual_minor_nonzero hn hx hroot σ z hz e ij
    have hp : (x (σ 4):F) ≠ 0 := by exact_mod_cast (hx (σ 4)).ne'
    have zz : (n (σ (labelSlot i)):F)-n (σ (labelSlot j)) ≠ 0 := by
      intro hz'
      have Q := pivot_minor_pair hroot σ z hz e i j
      rw [hz',mul_zero] at Q
      exact mul_ne_zero h₀ h₁ Q
    rw [← J.mul h₀ h₁,pivot_minor_pair hroot σ z hz,J.mul (pow_ne_zero 2 hp) zz,J.sq hp]
  have sum := sum_congr (s₁ := (Finset.univ : Finset Signs)) rfl
    (fun e _ => row e)
  simp only [sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,← same] at sum
  have pos : 0 < (Fintype.card Signs:ℝ) := by exact_mod_cast Fintype.card_pos
  unfold fmean
  apply (div_eq_iff pos.ne').2
  linarith only [sum]

end StrongRudin.FixedPivot
#print axioms StrongRudin.FixedPivot.pivot_minor_pair
#print axioms StrongRudin.FixedPivot.actualMinor_sign_mean
namespace StrongRudin.FixedPivot
open Finset StrongRudin.Archimedean

def permSlot (σ : Pivot) (i : Fin 4) : Fin 4 :=
  ⟨(σ.val (labelSlot i)).val,by
    have h : σ.val (labelSlot i) ≠ (4:Fin 5) := by
      intro e
      have p := σ.val.injective (e.trans σ.property.symm)
      have pp : i.val = 4 := congrArg Fin.val p
      omega
    have p : (σ.val (labelSlot i)).val < 5 := (σ.val (labelSlot i)).isLt
    by_contra! contra
    apply h
    exact Fin.ext (by omega)⟩

theorem labelSlot_permSlot (σ : Pivot) (i : Fin 4) :
    labelSlot (permSlot σ i) = σ.val (labelSlot i) := by
  apply Fin.ext
  rfl

theorem permSlot_injective (σ : Pivot) : Function.Injective (permSlot σ) := by
  intro i j h
  have p := congrArg labelSlot h
  rw [labelSlot_permSlot,labelSlot_permSlot] at p
  exact slot_injective (σ.val.injective p)

set_option maxHeartbeats 0 in
set_option maxRecDepth 30000 in
private theorem fixed_pair_count : ∀ i j a b : Fin 4, i ≠ j →
    ((univ : Finset Pivot).filter (fun σ => (permSlot σ i,permSlot σ j) = (a,b))).card =
      if a=b then 0 else 2 := by decide +kernel

private theorem pivot_card : Fintype.card Pivot = 24 := by decide +kernel

/-- Every ordered distinct nonpivot pair occurs twice among the 24
permutations, with the largest position always fixed. -/
theorem fixed_pair_mean {i j : Fin 4} (ij : i ≠ j) {F : Fin 4 → Fin 4 → ℝ}
    (hf : ∀ k, F k k = 0) :
    fmean (fun σ : Pivot => F (permSlot σ i) (permSlot σ j)) =
      (∑ a, ∑ b, F a b)/12 := by
  have e := sum_fiberwise_of_maps_to'
    (s := (univ : Finset Pivot)) (t := (univ : Finset (Fin 4 × Fin 4)))
    (g := fun σ => (permSlot σ i,permSlot σ j))
    (fun _ _ => mem_univ _) (fun p => F p.1 p.2)
  have hh (p : Fin 4 × Fin 4) (_ : p ∈ (univ : Finset (Fin 4 × Fin 4))) :
      (∑ _σ ∈ (univ : Finset Pivot).filter (fun σ => (permSlot σ i,permSlot σ j)=p), F p.1 p.2)
        = 2*F p.1 p.2 := by
    obtain ⟨x,y⟩ := p
    rw [sum_const,nsmul_eq_mul,fixed_pair_count i j x y ij]
    split <;> rename_i he
    · subst y; simp only [hf x,mul_zero]
    · norm_num
  rw [sum_congr rfl hh, ← mul_sum, ← Finset.univ_product_univ, Finset.sum_product] at e
  unfold fmean
  rw [← e,pivot_card]
  norm_num
  ring

theorem symmetric_six_pairs (F : Fin 4 → Fin 4 → ℝ) (diag : ∀ i, F i i = 0)
    (symm : ∀ i j, F i j=F j i) :
    (∑ a, ∑ b, F a b) =
      2*(F 0 1+F 0 2+F 0 3+F 1 2+F 1 3+F 2 3) := by
  simp only [Fin.sum_univ_four,diag]
  linarith only [symm 1 0,symm 2 0,symm 3 0,symm 2 1,symm 3 1,symm 3 2]

end StrongRudin.FixedPivot
#print axioms StrongRudin.FixedPivot.fixed_pair_mean
#print axioms StrongRudin.FixedPivot.symmetric_six_pairs
namespace StrongRudin.FixedPivot
open Finset StrongRudin.Archimedean

variable {F : Type*} [Field F] [CharZero F]

noncomputable def pairLog (J : MixedLog F) (n : Fin 5 → ℕ) (i j : Fin 4) : ℝ :=
  if i=j then 0 else J.value ((n (labelSlot i):F)-n (labelSlot j))

noncomputable def nonpivotSix (J : MixedLog F) (n : Fin 5 → ℕ) : ℝ :=
  pairLog J n 0 1 + pairLog J n 0 2 + pairLog J n 0 3 +
    pairLog J n 1 2 + pairLog J n 1 3 + pairLog J n 2 3

omit [CharZero F] in
private theorem pairLog_diag (J : MixedLog F) (n : Fin 5 → ℕ) (i : Fin 4) :
    pairLog J n i i=0 := by simp [pairLog]

private theorem pairLog_symm (J : MixedLog F) {n : Fin 5 → ℕ} (hn : StrictMono n)
    (i j : Fin 4) : pairLog J n i j = pairLog J n j i := by
  unfold pairLog
  by_cases h : i = j
  · subst j; simp
  · rw [if_neg h,if_neg (Ne.symm h)]
    have d : (n (labelSlot j):F)-n (labelSlot i) ≠ 0 := by
      apply sub_ne_zero.mpr
      intro he
      have nz : n (labelSlot j) = n (labelSlot i) := by exact_mod_cast he
      exact (Ne.symm h) (slot_injective (hn.injective nz))
    nth_rewrite 1 [← neg_sub]
    exact J.neg d

private theorem fmean_add {α : Type*} [Fintype α] (f g : α → ℝ) :
    fmean (fun v => f v+g v) = fmean f+fmean g := by
  simp only [fmean,sum_add_distrib,add_div]

private theorem fmean_mul {α : Type*} [Fintype α] (r : ℝ) (f : α → ℝ) :
    fmean (fun v => r*f v) = r*fmean f := by
  simp only [fmean,← mul_sum,mul_div_assoc]

private theorem fmean_const {α : Type*} [Fintype α] [Nonempty α] (r : ℝ) :
    fmean (fun _ : α => r) = r := by
  have p : 0 < (Fintype.card α:ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [fmean,sum_const,card_univ,nsmul_eq_mul]
  exact (div_eq_iff p.ne').2 (mul_comm _ _)

theorem actualMinor_fixed_mean (J : MixedLog F)
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0 < x i) (hroot : ∀ i, (x i)^2=a+q*n i)
    (z : Label → Fin 4 → F)
    (hz : ∀ σ i, (z σ i)^2 = (n (σ 4):F)-n (σ (labelSlot i)))
    {i j : Fin 4} (ij : i ≠ j) :
    fmean (fun u : Pivot × Signs => J.value (actualMinor x u.1.val (z u.1.val) u.2 i j)) =
      J.value (x 4:F) + nonpivotSix J n /12 := by
  rw [fmean_product]
  have row (σ : Pivot) :
      fmean (fun e : Signs => J.value (actualMinor x σ.val (z σ.val) e i j)) =
        J.value (x 4:F)+(1/2)*pairLog J n (permSlot σ i) (permSlot σ j) := by
    rw [actualMinor_sign_mean J hn hx hroot _ _ (hz _) ij,σ.property]
    unfold pairLog
    rw [if_neg (fun e => ij (permSlot_injective σ e)),labelSlot_permSlot,labelSlot_permSlot]
    ring
  simp_rw [row]
  rw [fmean_add,fmean_const,fmean_mul,fixed_pair_mean ij (pairLog_diag J n),
    symmetric_six_pairs _ (pairLog_diag J n) (pairLog_symm J hn)]
  unfold nonpivotSix
  ring

/-- Only the third initial coordinate enters the mean after two lifts.
The old all-pivot expression X does not enter this identity. -/
theorem initial_third_fixed_mean (J : MixedLog F)
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0 < x i) (hroot : ∀ i, (x i)^2=a+q*n i)
    (z : Label → Fin 4 → F)
    (hz : ∀ σ i, (z σ i)^2 = (n (σ 4):F)-n (σ (labelSlot i))) :
    fmean (fun u : Pivot × Signs =>
      J.value ((fieldPair x z (u.1.val,u.2)).2-(fieldPair x z (u.1.val,u.2)).1)) =
      2*J.value (x 4:F) + nonpivotSix J n /6 := by
  have row (u : Pivot × Signs) :
    J.value ((fieldPair x z (u.1.val,u.2)).2-(fieldPair x z (u.1.val,u.2)).1) =
      J.value (actualMinor x u.1.val (z u.1.val) u.2 0 3) +
      J.value (actualMinor x u.1.val (z u.1.val) u.2 1 2) := by
    rw [pair_third_field,J.mul
      (actual_minor_nonzero hn hx hroot _ _ (hz _) _ (by decide)).1
      (actual_minor_nonzero hn hx hroot _ _ (hz _) _ (by decide)).1]
  simp_rw [row]
  rw [fmean_add,actualMinor_fixed_mean J hn hx hroot z hz (by decide),
    actualMinor_fixed_mean J hn hx hroot z hz (by decide)]
  ring

end StrongRudin.FixedPivot
#print axioms StrongRudin.FixedPivot.actualMinor_fixed_mean
#print axioms StrongRudin.FixedPivot.initial_third_fixed_mean
namespace StrongRudin.FixedPivot
open Real Finset StrongRudin.Archimedean

def natDist (n : Fin 5 → ℕ) (i j : Fin 5) : ℕ := n j - n i

def nonpivotProduct (n : Fin 5 → ℕ) : ℕ :=
  natDist n 0 1 * natDist n 0 2 * natDist n 0 3 * natDist n 1 2 * natDist n 1 3 * natDist n 2 3

def pivotProduct (n : Fin 5 → ℕ) : ℕ :=
  natDist n 0 4 * natDist n 1 4 * natDist n 2 4 * natDist n 3 4

private theorem dist_pos {n : Fin 5 → ℕ} (hn : StrictMono n)
    {i j : Fin 5} (ij : i < j) : 0 < natDist n i j :=
  Nat.sub_pos_of_lt (hn ij)

theorem windowProduct_split {n : Fin 5 → ℕ} (hn : StrictMono n) :
    windowProductNat n = nonpivotProduct n*pivotProduct n := by
  let f (i j : Fin 5) := ((n i:ℤ)-(n j:ℤ)).natAbs
  have hf (i j : Fin 5) (ij : i ≤ j) : f i j=natDist n i j := by
    have hi := hn.monotone ij
    have z : (n i:ℤ) ≤ n j := by exact_mod_cast hi
    have k : (f i j:ℤ) = (n j:ℤ)-n i := by
      dsimp only [f]
      rw [Int.natCast_natAbs,abs_of_nonpos (sub_nonpos.mpr z), neg_sub]
    rw [← Int.natCast_sub hi] at k
    exact_mod_cast k
  change f 0 1*f 0 2*f 0 3*f 0 4*f 1 2*f 1 3*f 1 4*f 2 3*f 2 4*f 3 4 = _
  rw [hf 0 1 (by decide),hf 0 2 (by decide),hf 0 3 (by decide),hf 0 4 (by decide),
    hf 1 2 (by decide),hf 1 3 (by decide),hf 1 4 (by decide),hf 2 3 (by decide),
    hf 2 4 (by decide),hf 3 4 (by decide)]
  unfold nonpivotProduct pivotProduct
  ring

private theorem oddComp_pos {u : ℕ} (hu : 0 < u) : 0 < oddComplement u :=
  Nat.pos_of_ne_zero (ne_zero_of_dvd_ne_zero hu.ne' (Nat.ordCompl_dvd u 2))

private theorem odd_log_mul {u v : ℕ} (hu : 0 < u) (hv : 0 < v) :
    log (oddComplement (u*v)) = log (oddComplement u)+log (oddComplement v) := by
  have h : oddComplement (u*v)=oddComplement u*oddComplement v := Nat.ordCompl_mul u v 2
  rw [h,Nat.cast_mul, log_mul]
  · exact_mod_cast (oddComp_pos hu).ne'
  · exact_mod_cast (oddComp_pos hv).ne'

private theorem pivotProduct_pos {n : Fin 5 → ℕ} (hn : StrictMono n) :
    0 < pivotProduct n := by
  unfold pivotProduct
  repeat' apply mul_pos
  all_goals exact dist_pos hn (by decide)

private theorem nonpivotProduct_pos {n : Fin 5 → ℕ} (hn : StrictMono n) :
    0 < nonpivotProduct n := by
  unfold nonpivotProduct
  repeat' apply mul_pos
  all_goals exact dist_pos hn (by decide)

theorem pivotProduct_log_eq {n : Fin 5 → ℕ} (hn : StrictMono n) :
    log (pivotProduct n) = pivotLog (fun i => (n i:ℝ)) := by
  have L (i : Fin 5) (h : i < 4) : (natDist n i 4:ℝ) = (n 4:ℝ)-n i :=
    Nat.cast_sub (hn.monotone h.le)
  have pp (i : Fin 5) (h : i < 4) : 0 < (natDist n i 4:ℝ) := by exact_mod_cast dist_pos hn h
  unfold pivotProduct pivotLog
  push_cast
  rw [log_mul (by positivity [pp 0 (by decide),pp 1 (by decide),pp 2 (by decide)]) (pp 3 (by decide)).ne',
    log_mul (by positivity [pp 0 (by decide),pp 1 (by decide)]) (pp 2 (by decide)).ne',
    log_mul (pp 0 (by decide)).ne' (pp 1 (by decide)).ne',
    L 0 (by decide),L 1 (by decide),L 2 (by decide),L 3 (by decide)]

/-- The odd nonpivot contribution has exactly the right subtraction O−R:
the omitted odd part of the full pivot product is bounded by that product. -/
theorem odd_nonpivot_log_lower {n : Fin 5 → ℕ} (hn : StrictMono n) :
    log (oddComplement (windowProductNat n)) - pivotLog (fun i => (n i:ℝ)) ≤
      log (oddComplement (nonpivotProduct n)) := by
  have h := windowProduct_split hn
  rw [h,odd_log_mul (nonpivotProduct_pos hn) (pivotProduct_pos hn),← pivotProduct_log_eq hn]
  have odd_pos : 0 < (oddComplement (pivotProduct n):ℝ) := by exact_mod_cast oddComp_pos (pivotProduct_pos hn)
  have b : (oddComplement (pivotProduct n):ℝ) ≤ pivotProduct n := by
    exact_mod_cast (Nat.ordCompl_le (pivotProduct n) 2)
  linarith only [log_le_log odd_pos b]

variable {F : Type*} [Field F] [CharZero F]

/-- The exact six-pair J sum equals the log of the odd part of the
nonpivot Vandermonde for every mixed log with the usual rational values. -/
theorem nonpivotSix_eq_odd_log (J : MixedLog F) {n : Fin 5 → ℕ} (hn : StrictMono n)
    (Jnat : ∀ u : ℕ, 0 < u → J.value (u:F) = log (oddComplement u)) :
    nonpivotSix J n = log (oddComplement (nonpivotProduct n)) := by
  have eq (i j : Fin 4) (h : i<j) :
      pairLog J n i j = log (oddComplement (natDist n (labelSlot i) (labelSlot j))) := by
    unfold pairLog
    rw [if_neg h.ne]
    have ij : labelSlot i < labelSlot j := h
    have hs : (natDist n (labelSlot i) (labelSlot j):F) =
        (n (labelSlot j):F)-n (labelSlot i) := Nat.cast_sub (hn.monotone ij.le)
    rw [← neg_sub, J.neg (by
      rw [← hs]; exact_mod_cast (dist_pos hn ij).ne'),← hs,Jnat _ (dist_pos hn ij)]
  unfold nonpivotSix nonpivotProduct
  rw [eq 0 1 (by decide),eq 0 2 (by decide),eq 0 3 (by decide),eq 1 2 (by decide),
    eq 1 3 (by decide),eq 2 3 (by decide)]
  have d01 := dist_pos hn (show (0:Fin 5)<1 by decide)
  have d02 := dist_pos hn (show (0:Fin 5)<2 by decide)
  have d03 := dist_pos hn (show (0:Fin 5)<3 by decide)
  have d12 := dist_pos hn (show (1:Fin 5)<2 by decide)
  have d13 := dist_pos hn (show (1:Fin 5)<3 by decide)
  have d23 := dist_pos hn (show (2:Fin 5)<3 by decide)
  rw [odd_log_mul (by positivity) d23,odd_log_mul (by positivity) d13,
    odd_log_mul (by positivity) d12,odd_log_mul (by positivity) d03,odd_log_mul d01 d02]
  rfl

end StrongRudin.FixedPivot
#print axioms StrongRudin.FixedPivot.odd_nonpivot_log_lower
#print axioms StrongRudin.FixedPivot.nonpivotSix_eq_odd_log
namespace StrongRudin.FixedPivot
open Real Finset StrongRudin.Archimedean
variable {F : Type*} [Field F] [CharZero F]

abbrev PivotChoice := Pivot × Signs

def liftIndex (u : PivotChoice) : InitialChoice := (u.1.val,u.2)

noncomputable def finalPivotMean {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (D : Lifts F n x) (f : F × F → ℝ) : ℝ :=
  fmean fun u : PivotChoice =>
    let p := liftIndex u
    phases D.j (fun t => phases D.j (fun s => f (stepPair (D.r' p t) s)) (D.s' p t)) (D.s p)

noncomputable def coordSum (J : MixedLog F) (p : F × F) : ℝ :=
  J.value p.1 + J.value p.2 + J.value (p.2-p.1)

omit [CharZero F] in
private theorem phases_three (j s : F) (f g h : F → ℝ) :
    phases j (fun t => f t+g t+h t) s =
      phases j f s+phases j g s+phases j h s := by unfold phases; ring

omit [CharZero F] in
private theorem phases_scale (j s : F) (c : ℝ) (f : F → ℝ) :
    phases j (fun t => c*f t) s = c*phases j f s := by unfold phases; ring

omit [CharZero F] in
private theorem branch_step_ne {a b r t : F} (ab : a≠b)
    (hr : r^4=a) (ht : t^4=b) : (stepPair r t).1 ≠ (stepPair r t).2 := by
  intro h
  have hd := step_third_field r t
  rw [h,sub_self,eq_comm,neg_eq_zero] at hd
  have d : r-t=0 := by by_contra ne; exact pow_ne_zero 2 ne hd
  apply ab
  rw [← hr, ← ht,sub_eq_zero.mp d]

private theorem left_step_mean (J : MixedLog F)
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} (D : Lifts F n x) (u : InitialChoice)
    (ha : (fieldPair x D.z u).1 ≠ (fieldPair x D.z u).2) :
    phases D.j (fun t => phases D.j (fun s => coordSum J (stepPair (D.r' u t) s))
        (D.s' u t)) (D.s u) =
      (3/4)*J.value ((fieldPair x D.z u).2-(fieldPair x D.z u).1) := by
  let r := D.r u
  let s := D.s u
  let b := (fieldPair x D.z u).2
  have bp : s^4=b := D.s_pow u
  have ing (t : F) (ht : t^4=b) :
     phases D.j (fun s => coordSum J (stepPair (D.r' u t) s)) (D.s' u t) =
       (3/2)*J.value ((stepPair r t).2-(stepPair r t).1) := by
    have ls := mixed_log_one_step J D.j_sq (branch_step_ne ha (D.r_pow u) ht)
      (D.r'_pow u t ht) (D.s'_pow u t ht)
    unfold coordSum
    rw [phases_three,ls.1,ls.2.1,ls.2.2]
    change _ = (3/2)*J.value ((stepPair (D.r u) t).2-(stepPair (D.r u) t).1)
    ring
  have negp (z : F) : (-z)^4=z^4 := by ring
  have j4 : D.j^4 = 1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,D.j_sq]; ring
  have jp : (D.j*s)^4=b := by rw [mul_pow,j4,one_mul,bp]
  have e₁ := ing s bp
  have e₂ := ing (-s) ((negp s).trans bp)
  have e₃ := ing (D.j*s) jp
  have e₄ := ing (-(D.j*s)) ((negp _).trans jp)
  have mr := (mixed_log_one_step J D.j_sq ha (D.r_pow u) (D.s_pow u)).2.2
  have eq :
    phases D.j (fun t => phases D.j (fun s => coordSum J (stepPair (D.r' u t) s))
        (D.s' u t)) s =
      phases D.j (fun t => (3/2)*J.value ((stepPair r t).2-(stepPair r t).1)) s := by
    unfold phases at e₁ e₂ e₃ e₄ ⊢
    dsimp only at e₁ e₂ e₃ e₄ ⊢
    rw [e₁,e₂,e₃,e₄]
  rw [eq,phases_scale,mr]
  ring

theorem actual_pair_field_distinct {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0 < x i) (hroot : ∀ i, (x i)^2=a+q*n i)
    (D : Lifts F n x) (u : InitialChoice) :
    (fieldPair x D.z u).1 ≠ (fieldPair x D.z u).2 := by
  obtain ⟨σ,e⟩ := u
  have rr := pair_third_field x D.z σ e
  have ha := (actual_minor_nonzero hn hx hroot σ (D.z σ) (D.z_sq σ) e (i:=0) (j:=3) (by decide)).1
  have hb := (actual_minor_nonzero hn hx hroot σ (D.z σ) (D.z_sq σ) e (i:=1) (j:=2) (by decide)).1
  intro h
  rw [h,sub_self] at rr
  exact mul_ne_zero ha hb rr.symm

/-- Exact common coordinate charge for the largest-root pivot; no
source-wise expectation is supplied as an input. -/
theorem fixed_pivot_coordinate_charge (J : MixedLog F)
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0 < x i) (hroot : ∀ i, (x i)^2=a+q*n i)
    (D : Lifts F n x) :
    (2/3:ℝ)*finalPivotMean D (coordSum J) = J.value (x 4:F)+nonpivotSix J n/12 := by
  have row (u : PivotChoice) :
      phases D.j (fun t => phases D.j (fun s => coordSum J (stepPair (D.r' (liftIndex u) t) s))
          (D.s' (liftIndex u) t)) (D.s (liftIndex u)) =
        (3/4)*J.value ((fieldPair x D.z (liftIndex u)).2-(fieldPair x D.z (liftIndex u)).1) :=
    left_step_mean J D _ (actual_pair_field_distinct hn hx hroot D _)
  have e : finalPivotMean D (coordSum J) = (3/4)*fmean (fun u : PivotChoice =>
      J.value ((fieldPair x D.z (u.1.val,u.2)).2-(fieldPair x D.z (u.1.val,u.2)).1)) := by
    unfold finalPivotMean
    exact (congrArg fmean (funext row)).trans (fmean_mul _ _)
  rw [e,initial_third_fixed_mean J hn hx hroot D.z D.z_sq]
  ring

end StrongRudin.FixedPivot
#print axioms StrongRudin.FixedPivot.fixed_pivot_coordinate_charge
namespace StrongRudin.FixedPivot
open Real Finset StrongRudin.Archimedean
variable {F : Type*} [Field F] [CharZero F]

private theorem pivot_odd {q a : ℤ} {n : ℕ} {x : ℤ}
    (hq : 8 ∣ q) (cp : IsCoprime a q) (hit : x^2=a+q*n) : ¬ (2:ℤ) ∣ x := by
  have ev : (2:ℤ) ∣ q := (by decide : (2:ℤ) ∣ 8).trans hq
  intro hx
  have evq : (2:ℤ) ∣ q*n := dvd_mul_of_dvd_left ev _
  have evx : (2:ℤ) ∣ x^2 := by rw [pow_two]; exact dvd_mul_of_dvd_left hx _
  have eva : (2:ℤ) ∣ a := by
    rw [show a = x^2-q*n by linarith only [hit]]
    exact dvd_sub evx evq
  have u := (cp.symm.of_isCoprime_of_dvd_left ev).isUnit_of_dvd eva
  exact (by decide : ¬ IsUnit (2:ℤ)) u

private theorem log_pivot_root {q a b : ℤ} {n : ℕ} (hit : b^2=a+q*n) :
    log (b:ℝ) = progressionLogRoot q a n := by
  have eq : (b:ℝ)^2 = (a:ℝ)+(q:ℝ)*(n:ℝ) := by exact_mod_cast hit
  unfold progressionLogRoot
  rw [← eq,log_pow]
  ring

private theorem mixedLog_pivot_root (J : MixedLog F)
    {q a b : ℤ} {n : ℕ} (hq : 8 ∣ q) (cp : IsCoprime a q) (hb : 0 < b)
    (hit : b^2=a+q*n)
    (Jnat : ∀ u : ℕ, 0 < u → J.value (u:F)=log (oddComplement u)) :
    J.value (b:F)=progressionLogRoot q a n := by
  let m := b.toNat
  have cast : (m:ℤ)=b := Int.toNat_of_nonneg hb.le
  have mpos : 0 < m := by exact_mod_cast (show 0 < (m:ℤ) by rw [cast]; exact hb)
  have no : ¬ (2:ℕ) ∣ m := by
    intro h
    have dv : (2:ℤ) ∣ (m:ℤ) := by exact_mod_cast h
    rw [cast] at dv
    exact pivot_odd hq cp hit dv
  have comp : oddComplement m = m := by
    unfold oddComplement
    rw [Nat.factorization_eq_zero_of_not_dvd no,pow_zero,Nat.div_one]
  have cg : (m:F)=(b:F) := by exact_mod_cast cast
  rw [← cg,Jnat m mpos,comp]
  have rr : (m:ℝ)=(b:ℝ) := by exact_mod_cast cast
  rw [rr]
  exact log_pivot_root hit

/-- The paper's actual charge uses the full pivot product R, not its odd
part. Every coordinate is evaluated on the same branch ensemble. -/
theorem fixed_pivot_charge_lower (J : MixedLog F)
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} {q a : ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0 < x i) (hroot : ∀ i, (x i)^2=a+q*n i)
    (q8 : 8 ∣ q) (cp : IsCoprime a q) (D : Lifts F n x)
    (Jnat : ∀ u : ℕ, 0 < u → J.value (u:F)=log (oddComplement u)) :
    progressionLogRoot q a (n 4)+(log (oddComplement (windowProductNat n)) -
      pivotLog (fun i => n i))/12 ≤ (2/3)*finalPivotMean D (coordSum J) := by
  rw [fixed_pivot_coordinate_charge J hn hx hroot D,
    mixedLog_pivot_root J q8 cp (hx 4) (hroot 4) Jnat,nonpivotSix_eq_odd_log J hn Jnat]
  linarith only [odd_nonpivot_log_lower hn]

end StrongRudin.FixedPivot
#print axioms StrongRudin.FixedPivot.fixed_pivot_charge_lower
namespace StrongRudin.FixedPivot
open Real Finset StrongRudin.Archimedean
variable {F : Type*} [Field F] [CharZero F]

/-- Make the common archimedean functional explicit, using the same
weighted embeddings for individual log coordinates and the norm. -/
noncomputable def normalizedEmbMean {I : Type*} [Fintype I] (w : I → ℕ)
    (f : I → ℝ) : ℝ :=
  (∑ i, (w i:ℝ)*f i)/(∑ i, (w i:ℝ))

private theorem nmean_add {I : Type*} [Fintype I] (w : I → ℕ) (f g : I → ℝ) :
    normalizedEmbMean w (fun i => f i+g i) = normalizedEmbMean w f+normalizedEmbMean w g := by
  simp only [normalizedEmbMean,mul_add,sum_add_distrib,add_div]

private theorem nmean_const {I : Type*} [Fintype I] (w : I → ℕ) (hw : 0 < ∑ i,w i) (c : ℝ) :
    normalizedEmbMean w (fun _ => c) = c := by
  have h : (0:ℝ) < ∑ i, (w i:ℝ) := by exact_mod_cast hw
  rw [normalizedEmbMean,← sum_mul]
  exact (div_eq_iff h.ne').2 (mul_comm _ _)

noncomputable def archCoordinate {I : Type*} [Fintype I] (φ : I → F →+* ℂ)
    (w : I → ℕ) (a : F) : ℝ :=
  normalizedEmbMean w (fun v => log ‖φ v a‖)

noncomputable def archTuple {I : Type*} [Fintype I] (φ : I → F →+* ℂ)
    (w : I → ℕ) (p : F × F) : ℝ :=
  normalizedEmbMean w (fun v => logNorm (φ v p.1) (φ v p.2))

omit [CharZero F] in
theorem archCoordinate_nat {I : Type*} [Fintype I] (φ : I → F →+* ℂ)
    (w : I → ℕ) (hw : 0 < ∑ i,w i) (k : ℕ) :
    archCoordinate φ w (k:F) = log (k:ℝ) := by
  unfold archCoordinate
  simp only [map_natCast, Complex.norm_natCast]
  exact nmean_const w hw _

omit [CharZero F] in
private theorem archCoordinate_mul {I : Type*} [Fintype I] (φ : I → F →+* ℂ)
    (w : I → ℕ) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    archCoordinate φ w (a*b) = archCoordinate φ w a+archCoordinate φ w b := by
  unfold archCoordinate
  have p : ∀ i, log ‖φ i (a*b)‖ = log ‖φ i a‖+log ‖φ i b‖ := by
    intro i
    rw [map_mul,norm_mul,log_mul
      (norm_pos_iff.mpr (fun h => ha ((φ i).injective (h.trans (map_zero _).symm)))).ne'
      (norm_pos_iff.mpr (fun h => hb ((φ i).injective (h.trans (map_zero _).symm)))).ne']
  simp_rw [p]
  exact nmean_add w _ _

omit [CharZero F] in
private theorem archCoordinate_neg {I : Type*} [Fintype I] (φ : I → F →+* ℂ)
    (w : I → ℕ) (a : F) :
    archCoordinate φ w (-a) = archCoordinate φ w a := by
  simp [archCoordinate,map_neg,norm_neg]

/-- The exact normalization required at the dyadic side of J; the actual
finite place family still supplies these ordinary log identities. -/
structure DyadicCoordinateLog (F : Type*) [Field F] where
  value : F → ℝ
  mul : ∀ {a b : F}, a ≠ 0 → b ≠ 0 → value (a*b) = value a+value b
  neg : ∀ {a : F}, a ≠ 0 → value (-a) = value a
  nat_eq : ∀ k : ℕ, 0 < k → value (k:F) = -(k.factorization 2:ℝ)*log 2

/-- J with the actual weighted archimedean family and a normalized
dyadic coordinate log. -/
noncomputable def mixedFromPlaces {I : Type*} [Fintype I] (φ : I → F →+* ℂ)
    (w : I → ℕ) (hw : 0 < ∑ i,w i) (d : DyadicCoordinateLog F) : MixedLog F :=
  { value := fun a => d.value a + archCoordinate φ w a
    mul := fun ha hb => by rw [d.mul ha hb,archCoordinate_mul φ w ha hb]; ring
    neg := fun ha => by rw [d.neg ha,archCoordinate_neg]
    two := by
      have e := d.nat_eq 2 (by decide)
      rw [show ((2:F)) = ((2:ℕ):F) by norm_num,e,archCoordinate_nat φ w hw]
      rw [Nat.Prime.factorization_self Nat.prime_two]
      norm_num }

omit [CharZero F] in
theorem mixedFromPlaces_nat {I : Type*} [Fintype I] (φ : I → F →+* ℂ)
    (w : I → ℕ) (hw : 0 < ∑ i,w i) (d : DyadicCoordinateLog F)
    (u : ℕ) (hu : 0 < u) :
    (mixedFromPlaces φ w hw d).value (u:F)=log (oddComplement u) := by
  change d.value (u:F)+archCoordinate φ w (u:F)=_
  rw [d.nat_eq u hu,archCoordinate_nat φ w hw]
  have e : (oddComplement u)*2^u.factorization 2 = u :=
    Nat.div_mul_cancel (Nat.ordProj_dvd u 2)
  have f : (oddComplement u:ℝ)*2^(u.factorization 2)=(u:ℝ) := by exact_mod_cast e
  have b : (0:ℝ)<oddComplement u := by exact_mod_cast oddComp_pos hu
  nth_rewrite 1 [← f]
  rw [log_mul b.ne' (by positivity),log_pow]
  ring

end StrongRudin.FixedPivot
#print axioms StrongRudin.FixedPivot.mixedFromPlaces_nat
namespace StrongRudin.FixedPivot
open Real Finset StrongRudin.Archimedean
variable {F : Type*} [Field F] {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
variable (D : Lifts F n x)

private theorem phases_add (j s : F) (f g : F → ℝ) :
    phases j (fun t => f t+g t) s = phases j f s+phases j g s := by unfold phases; ring

private theorem phases_const (j s : F) (c : ℝ) :
    phases j (fun _ => c) s = c := by unfold phases; ring

theorem finalPivotMean_add (f g : F×F → ℝ) :
    finalPivotMean D (fun t => f t+g t) = finalPivotMean D f+finalPivotMean D g := by
  unfold finalPivotMean
  simp only [phases_add,fmean_add]

theorem finalPivotMean_mul (c : ℝ) (f : F×F → ℝ) :
    finalPivotMean D (fun t => c*f t) = c*finalPivotMean D f := by
  unfold finalPivotMean
  simp only [phases_scale,fmean_mul]

theorem finalPivotMean_const (c : ℝ) :
    finalPivotMean D (fun _ => c) = c := by
  unfold finalPivotMean
  simp only [phases_const,fmean_const]

theorem finalPivotMean_sub (f g : F×F → ℝ) :
    finalPivotMean D (fun t => f t-g t) = finalPivotMean D f-finalPivotMean D g := by
  have e (p : F×F) : f p-g p=f p+(-1:ℝ)*g p := by ring
  simp only [e,finalPivotMean_add,finalPivotMean_mul]
  ring

theorem finalPivotMean_sum {I : Type*} (s : Finset I) (f : I → F×F → ℝ) :
    finalPivotMean D (fun p => ∑ i ∈ s, f i p) = ∑ i ∈ s, finalPivotMean D (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty,finalPivotMean_const]
  | @insert i s ni ih =>
    simp only [sum_insert ni,finalPivotMean_add,ih]

/-- Preservation of inequalities on the exact branch support, not an
assumption about arbitrary arguments of the totalized lift functions. -/
theorem finalPivotMean_le (f g : F×F → ℝ)
    (h : ∀ (u : PivotChoice) t v, t^4=(fieldPair x D.z (liftIndex u)).2 →
      v^4=(stepPair (D.r (liftIndex u)) t).2 →
        f (stepPair (D.r' (liftIndex u) t) v) ≤ g (stepPair (D.r' (liftIndex u) t) v)) :
    finalPivotMean D f ≤ finalPivotMean D g := by
  have phase_le (s : F) (f g : F → ℝ) (h : ∀ t, t^4=s^4 → f t ≤ g t) :
      phases D.j f s ≤ phases D.j g s := by
    have negp (z : F) : (-z)^4=z^4 := by ring
    have j4 : D.j^4=1 := by rw [show (4:ℕ)=2*2 by decide,pow_mul,D.j_sq]; ring
    have pp : (D.j*s)^4=s^4 := by rw [mul_pow,j4,one_mul]
    unfold phases
    linarith only [h s rfl,h (-s) (negp s),h (D.j*s) pp,h (-(D.j*s)) ((negp _).trans pp)]
  have row (u : PivotChoice) :
     phases D.j (fun t => phases D.j (fun v => f (stepPair (D.r' (liftIndex u) t) v))
        (D.s' (liftIndex u) t)) (D.s (liftIndex u)) ≤
     phases D.j (fun t => phases D.j (fun v => g (stepPair (D.r' (liftIndex u) t) v))
        (D.s' (liftIndex u) t)) (D.s (liftIndex u)) := by
    apply phase_le
    intro t tpow
    have e := tpow.trans (D.s_pow (liftIndex u))
    apply phase_le
    intro v vpow
    exact h u t v e (vpow.trans (D.s'_pow _ _ e))
  unfold finalPivotMean fmean
  exact div_le_div_of_nonneg_right (sum_le_sum (fun u _ => row u)) (by positivity)

theorem mean_archTuple_matches_value {I : Type*} [Fintype I] (φ : I → F →+* ℂ)
    (w : I → ℕ) (hw : 0 < ∑ i,w i)
    {q a : ℤ} (hx : ∀ i, 0 ≤ x i) (hit : ∀ i, (x i)^2=a+q*n i) :
    finalPivotMean D (archTuple φ w) = value q a n := by
  let d : ℝ := ∑ v, (w v:ℝ)
  have lhs : finalPivotMean D (archTuple φ w) =
      (∑ v, (w v:ℝ)*D.meanOn (fun σ : Pivot => σ.val) (φ v))/d := by
    unfold archTuple normalizedEmbMean
    change finalPivotMean D (fun p => (∑ v, (w v:ℝ)*logNorm (φ v p.1) (φ v p.2))/d) = _
    simp only [div_eq_inv_mul,finalPivotMean_mul,finalPivotMean_sum]
    rfl
  rw [lhs,weighted_mean_eq D φ w hw]
  have y : (fun i => sqrt ((a:ℝ)+q*(n i:ℝ))) = fun i => (x i:ℝ) := by
    funext i
    rw [show (a:ℝ)+q*(n i:ℝ)=(x i:ℝ)^2 by exact_mod_cast (hit i).symm]
    exact sqrt_sq (by exact_mod_cast hx i)
  rw [value,y]

end StrongRudin.FixedPivot
#print axioms StrongRudin.FixedPivot.finalPivotMean_le
#print axioms StrongRudin.FixedPivot.mean_archTuple_matches_value
namespace StrongRudin.FixedPivot
open Real Finset StrongRudin.Archimedean
variable {F : Type*} [Field F] [CharZero F]

/-- The two finite-place contributions share their source data with the
symmetric height: no independent choices of G, B or H are admitted. -/
structure FinitePlaceTerms (F : Type*) where
  oddPayoff : F × F → ℝ
  dyadicPayoff : F × F → ℝ
  oddHeight : F × F → ℝ
  dyadicLogNorm : F × F → ℝ

namespace FinitePlaceTerms
variable (P : FinitePlaceTerms F)

def Gfun (p : F × F) : ℝ := P.oddPayoff p-2*P.oddHeight p
def Bfun (p : F × F) : ℝ := P.dyadicPayoff p-2*P.dyadicLogNorm p

noncomputable def commonHeight {I : Type*} [Fintype I] (φ : I → F →+* ℂ) (w : I → ℕ)
    (j : MixedLog F) (p : F × F) : ℝ :=
  P.oddHeight p+P.dyadicLogNorm p+archTuple φ w p-(1/3)*coordSum j p

end FinitePlaceTerms

/-- Exact remaining spectral slot in FixedPivot.Estimates. Pointwise
OpenAI bounds are used only on the two successive fourth-root orbits;
the arithmetic pivot, both finite-place terms and the symmetric height
are carried by the same data. The left coefficient is the actual
M+(O−R)/12 rather than an assumed average of coordinate logs. -/
theorem fixed_pivot_spec_from_places {I : Type*} [Fintype I]
    {q a : ℤ} {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}
    (hn : StrictMono n) (hx : ∀ i, 0 < x i) (hit : ∀ i, (x i)^2=a+q*n i)
    (cp : IsCoprime a q) (dv : 8 ∣ q)
    (D : Lifts F n x) (φ : I → F →+* ℂ) (w : I → ℕ) (hw : 0 < ∑ i,w i)
    (δ : DyadicCoordinateLog F) (P : FinitePlaceTerms F)
    (spec : let j := mixedFromPlaces φ w hw δ
      ∀ (u : PivotChoice) t v, t^4=(fieldPair x D.z (liftIndex u)).2 →
        v^4=(stepPair (D.r (liftIndex u)) t).2 →
        let p := stepPair (D.r' (liftIndex u) t) v
        P.oddPayoff p+P.dyadicPayoff p ≤ 2*P.commonHeight φ w j p-0.7) :
    finalPivotMean D P.Gfun + finalPivotMean D P.Bfun +
        progressionLogRoot q a (n 4) +
        (log (oddComplement (windowProductNat n))-pivotLog (fun i => n i))/12 ≤
      2*value q a n-0.7 := by
  let j := mixedFromPlaces φ w hw δ
  have avg := finalPivotMean_le D (fun p => P.oddPayoff p+P.dyadicPayoff p)
      (fun p => 2*P.commonHeight φ w j p-0.7) spec
  unfold FinitePlaceTerms.commonHeight at avg
  simp only [finalPivotMean_add,finalPivotMean_sub,finalPivotMean_mul,finalPivotMean_const] at avg
  have ch := fixed_pivot_charge_lower j hn hx hit dv cp D (mixedFromPlaces_nat φ w hw δ)
  have ah := mean_archTuple_matches_value D φ w hw (fun i => (hx i).le) hit
  unfold FinitePlaceTerms.Bfun FinitePlaceTerms.Gfun
  simp only [finalPivotMean_sub,finalPivotMean_mul]
  linarith only [avg,ch,ah]

end StrongRudin.FixedPivot
#print axioms StrongRudin.FixedPivot.fixed_pivot_spec_from_places
