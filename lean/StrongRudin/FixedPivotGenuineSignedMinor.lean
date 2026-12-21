import StrongRudin.FixedPivotActualWindowLowNat
import StrongRudin.FixedPivotOddGaugedWidth

namespace StrongRudin.FixedPivot

/-- A positive valuation of the primitive pivot makes the step a unit. -/
theorem step_val_zero_of_pivot {p : ℕ} [Fact p.Prime] {q b : ℤ}
    (hc : IsCoprime b q) (hu : 0 < padicValInt p b) :
    padicValRat p (q:ℚ) = 0 := by
  rw [padicValRat.of_int]
  by_contra hn
  have hb : (p:ℤ) ∣ b := by
    have h := (padicValInt_dvd_iff (p:=p) 1 b).mpr (Or.inr (by omega))
    simpa using h
  have hq' : (p:ℤ) ∣ q := by
    have h := (padicValInt_dvd_iff (p:=p) 1 q).mpr (Or.inr (by omega))
    simpa using h
  obtain ⟨x,y,he⟩ := hc
  have h1 : (p:ℤ) ∣ 1 := he ▸ dvd_add (dvd_mul_of_dvd_right hb x)
    (dvd_mul_of_dvd_right hq' y)
  exact (Fact.out : p.Prime).not_dvd_one (by exact_mod_cast h1)

/-- Normalization by the radical square. -/
theorem normalized_square_eq {q b x D : ℚ} (hD : D ≠ 0)
    (h : x^2 = b^2-q*D) : x^2/D = b^2/D-q := by
  field_simp
  linear_combination h

/-- Exact valuation in the branch 2u>aᵢ: xᵢ²/Dᵢ is a unit. -/
theorem normalized_square_val_zero {p : ℕ} [Fact p.Prime] {q b x D : ℚ}
    (hq : q ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0) (hD : D ≠ 0)
    (hunit : padicValRat p q = 0)
    (hlt : padicValRat p D < 2*padicValRat p b)
    (h : x^2 = b^2-q*D) :
    padicValRat p (x^2/D) = 0 := by
  have hi : 0 < padicValRat p (b^2/D) := by
    rw [padicValRat.div (pow_ne_zero _ hb) hD, padicValRat.pow]
    norm_num
    omega
  have hv : padicValRat p (-q) < padicValRat p (b^2/D) := by
    rwa [padicValRat.neg, hunit]
  have hne : (-q)+(b^2/D) ≠ 0 := by
    rw [add_comm,← sub_eq_add_neg,← normalized_square_eq hD h]
    exact div_ne_zero (pow_ne_zero _ hx) hD
  rw [normalized_square_eq hD h, sub_eq_add_neg, add_comm,
    padicValRat.add_eq_of_lt hne (neg_ne_zero.mpr hq)
      (div_ne_zero (pow_ne_zero _ hb) hD) hv,
    padicValRat.neg, hunit]

/-- Pair difference gives the valuation budget of the two factors
(difference and sum) before the local choice of sign. -/
theorem normalized_pair_val {p : ℕ} [Fact p.Prime] {q b xi xj Di Dj : ℚ}
    (hb : b ≠ 0) (hi : Di ≠ 0) (hj : Dj ≠ 0) (hij : Dj-Di ≠ 0)
    (hxi : xi^2 = b^2-q*Di) (hxj : xj^2 = b^2-q*Dj) :
    padicValRat p (xi^2/Di-xj^2/Dj) =
      2*padicValRat p b + padicValRat p (Dj-Di) -
        padicValRat p Di - padicValRat p Dj := by
  have he : xi^2/Di-xj^2/Dj = (b^2*(Dj-Di))/(Di*Dj) := by
    rw [normalized_square_eq hi hxi, normalized_square_eq hj hxj]
    field_simp
    ring
  rw [he, padicValRat.div (mul_ne_zero (pow_ne_zero _ hb) hij) (mul_ne_zero hi hj),
    padicValRat.mul (pow_ne_zero _ hb) hij, padicValRat.mul hi hj, padicValRat.pow]
  norm_num
  ring

/-- The valuation g_ij is that of the original index difference:
subtracting the pivot distances cancels the pivot. -/
theorem normalized_index_pair_val {p : ℕ} [Fact p.Prime]
    {q a b xi xj N ni nj : ℚ} (hb : b ≠ 0) (hi : ni < N) (hj : nj < N)
    (hij : ni ≠ nj) (hB : b^2 = a+q*N)
    (hI : xi^2 = a+q*ni) (hJ : xj^2 = a+q*nj) :
    padicValRat p (xi^2/(N-ni)-xj^2/(N-nj)) =
      2*padicValRat p b + padicValRat p (ni-nj) -
        padicValRat p (N-ni) - padicValRat p (N-nj) := by
  have h := normalized_pair_val (p := p) hb (sub_ne_zero.mpr (ne_of_gt hi))
    (sub_ne_zero.mpr (ne_of_gt hj)) (show (N-nj)-(N-ni) ≠ 0 by
      rwa [show (N-nj)-(N-ni)=ni-nj by ring, sub_ne_zero])
    (show xi^2 = b^2-q*(N-ni) by linear_combination hI-hB)
    (show xj^2 = b^2-q*(N-nj) by linear_combination hJ-hB)
  rwa [show (N-nj)-(N-ni)=ni-nj by ring] at h

end StrongRudin.FixedPivot


namespace StrongRudin.FixedPivot.OddHandoff
open StrongRudin.Archimedean WithZero

/-- Actual normalized units used in the coherent sign gauge. -/
noncomputable def actualGaugeRoot {F : Type*} [Field F] {n : Fin 5 → ℕ}
    {x : Fin 5 → ℤ} (D : Lifts F n x) (σ : Pivot) (i : Fin 4) : F :=
  (x (σ.val (labelSlot i)):F) / D.z σ.val i

/-- Literal strict-chart hChart on the canonical radicals. -/
theorem actualWindow_hChart {F : Type*} [Field F] [CharZero F]
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} (D : Lifts F n x) (R : RealOrder F)
    (Q : Valuation F ℤᵐ⁰) {p : ℕ} [Fact p.Prime] {e : ℤ}
    (he : 0 < e) (hv2 : rawExponent Q (2:F)=0)
    (vrat : ∀ r : ℚ, r≠0 → rawExponent Q (r:F)=e*padicValRat p r)
    (real : ∀ t : F, R.ν t=(rawExponent Q t:ℝ)/(e:ℝ))
    {q a : ℤ} (hq : q≠0) (hn : StrictMono n) (xp : ∀ j, 0 < x j)
    (hc : IsCoprime (x 4) q) (hit : ∀ j, (x j)^2=q*(n j:ℤ)+a)
    (σ : Pivot) (s : Signs) (i j : Fin 4)
    (active : OddSum.pivotVP n p<2*(x 4).toNat.factorization p) (hne : i≠j) :
    R.ν (actualMinor x σ.val (D.z σ.val) s i j) =
      oddPairOrder ((x 4).toNat.factorization p:ℝ)
        (slotVal n p σ i) (slotVal n p σ j) (gapVal n p σ i j)
        (gaugeEquiv Q (actualGaugeRoot D σ) (actualGaugeRoot D σ 0) s i)
        (gaugeEquiv Q (actualGaugeRoot D σ) (actualGaugeRoot D σ 0) s j) := by
  let v := rawExponent Q
  let y := actualGaugeRoot D σ
  let z := D.z σ.val
  let t (k : Fin 4) : ℤ := x (σ.val (labelSlot k))
  let d (k : Fin 4) := OddSum.pivotDistance n (permSlot σ k)
  let r (k : Fin 4) : ℚ := (t k:ℚ)^2/(d k:ℚ)
  let u := (x 4).toNat.factorization p
  let ai (k : Fin 4) := (d k).factorization p
  let g (k l : Fin 4) := ((d l:ℤ)-(d k:ℤ)).natAbs.factorization p
  have hB : (x 4)≠0 := (xp 4).ne'
  have hBu : padicValRat p ((x 4:ℤ):ℚ) = (u:ℤ) := by
    rw [padicVal_rat_natAbs_factorization hB, show (x 4).natAbs=(x 4).toNat by have := xp 4; omega]
  have hq0 : padicValRat p (q:ℚ)=0 := by
    apply step_val_zero_of_pivot hc
    rw [padicValRat.of_int] at hBu
    have hu : 0 < u := by dsimp [u]; omega
    omega
  have dpos (k : Fin 4) : 0 < d k := by
    unfold d OddSum.pivotDistance
    exact Nat.sub_pos_of_lt (hn (Fin.castSucc_lt_last _))
  have de (k : Fin 4) : (d k:ℤ)=(n 4:ℤ)-n (σ.val (labelSlot k)) := by
    unfold d OddSum.pivotDistance
    have hle : n (permSlot σ k).castSucc ≤ n 4 := (hn (Fin.castSucc_lt_last _)).le
    rw [Int.ofNat_sub hle]
    change (n 4:ℤ)-(n (labelSlot (permSlot σ k)):ℤ) = _
    rw [labelSlot_permSlot]
  have zd (k : Fin 4) : (z k)^2=(d k:F) := by
    rw [D.z_sq,σ.property]
    have hh := congrArg (fun A : ℤ => (A:F)) (de k).symm
    push_cast at hh
    exact hh
  have zn (k : Fin 4) : z k ≠ 0 := fun hh => by
    have h := zd k
    rw [hh,zero_pow (by decide)] at h
    exact (dpos k).ne' (by exact_mod_cast h.symm)
  have tp (k : Fin 4) : 0 < t k := xp _
  have sq (k : Fin 4) : (t k:ℚ)^2 = ((x 4:ℤ):ℚ)^2-(q:ℚ)*(d k:ℚ) := by
    have hh : (t k)^2=(x 4)^2-q*(d k:ℤ) := by
      rw [de]
      linear_combination hit (σ.val (labelSlot k))-hit 4
    exact_mod_cast hh
  have dval (k : Fin 4) : padicValRat p (d k:ℚ)= (ai k:ℤ) := by
    have hh := padicVal_rat_natAbs_factorization (p:=p) (t:=(d k:ℤ))
      (by exact_mod_cast (dpos k).ne')
    simpa only [Int.natAbs_natCast,Int.cast_natCast,ai] using hh
  have small (k : Fin 4) : (ai k:ℤ)<2*(u:ℤ) := by
    have HH := Finset.single_le_sum (s := (Finset.univ : Finset (Fin 4)))
      (f := fun l => (OddSum.pivotDistance n l).factorization p)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (permSlot σ k))
    change ai k ≤ OddSum.pivotVP n p at HH
    have HU : ai k < 2*u := HH.trans_lt active
    exact_mod_cast HU
  have ru (k : Fin 4) : padicValRat p (r k)=0 := by
    change padicValRat p ((t k:ℚ)^2/(d k:ℚ))=0
    apply normalized_square_val_zero (by exact_mod_cast hq)
      (by exact_mod_cast hB) (by exact_mod_cast (tp k).ne') (by exact_mod_cast (dpos k).ne')
      hq0 _ (sq k)
    rw [dval,hBu]
    exact small k
  have rn (k : Fin 4) : r k≠0 :=
    div_ne_zero (pow_ne_zero _ (by exact_mod_cast (tp k).ne')) (by exact_mod_cast (dpos k).ne')
  have ys (k : Fin 4) : (y k)^2=(r k:F) := by
    unfold y actualGaugeRoot r
    rw [div_pow]
    change ((t k:F)^2)/(z k)^2 = _
    rw [zd]
    push_cast
    rfl
  have yn (k : Fin 4) : y k≠0 := div_ne_zero (by exact_mod_cast (tp k).ne') (zn k)
  have yu (k : Fin 4) : v (y k)=0 := by
    have hh := vrat (r k) (rn k)
    rw [ru,mul_zero,← ys,pow_two,rawExponent_mul Q (yn k) (yn k)] at hh
    change v (y k)+v (y k)=0 at hh
    omega
  have dez (k l : Fin 4) (hkl : k≠l) : (d l:ℤ)-(d k:ℤ)≠0 := by
    rw [de l,de k]
    intro h
    have hh : n (σ.val (labelSlot k))=n (σ.val (labelSlot l)) := by omega
    exact hkl (permSlot_injective σ (Fin.ext (congrArg (fun j : Fin 5 => j.val) (hn.injective hh))))
  have gcast (k l : Fin 4) :
      (d l:ℚ)-(d k:ℚ)=(((d l:ℤ)-(d k:ℤ):ℤ):ℚ) := by
    simp only [Int.cast_sub,Int.cast_natCast]
  have pair (k l : Fin 4) (hkl : k≠l) :
      padicValRat p (r k-r l)=2*(u:ℤ)+(g k l:ℤ)-(ai k:ℤ)-(ai l:ℤ) := by
    have hh := normalized_pair_val (p:=p) (q:=(q:ℚ)) (b:=((x 4:ℤ):ℚ))
      (by exact_mod_cast hB) (by exact_mod_cast (dpos k).ne') (by exact_mod_cast (dpos l).ne')
      (show (d l:ℚ)-(d k:ℚ)≠0 by exact_mod_cast dez k l hkl) (sq k) (sq l)
    change padicValRat p (r k-r l) = _ at hh
    rw [hBu,gcast k l,padicVal_rat_natAbs_factorization (p:=p) (dez k l hkl),dval k,dval l] at hh
    exact hh
  have bud (k l : Fin 4) (hkl : k≠l) :
      0 < 2*(u:ℤ)+(g k l:ℤ)-(ai k:ℤ)-(ai l:ℤ) := by
    apply chartA_pair_budget_pos (small k) (small l)
    have H := padicValRat.min_le_padicValRat_add (p:=p)
      (q := (d l:ℚ)) (r := -(d k:ℚ))
      (by rw [← sub_eq_add_neg]; exact_mod_cast dez k l hkl)
    rw [← sub_eq_add_neg,padicValRat.neg,dval k,dval l,gcast k l,
      padicVal_rat_natAbs_factorization (p:=p) (dez k l hkl),min_comm] at H
    exact H
  have pairNZ (k l : Fin 4) (hkl : k≠l) : r k-r l≠0 := by
    intro hz
    have hh := pair k l hkl
    rw [hz,padicValRat.zero] at hh
    have H := bud k l hkl
    omega
  have sqOrder (k l : Fin 4) (hkl : k≠l) :
      v ((y k)^2-(y l)^2)=e*(2*(u:ℤ)+(g k l:ℤ)-(ai k:ℤ)-(ai l:ℤ)) := by
    unfold v
    rw [ys k,ys l,← Rat.cast_sub,vrat _ (pairNZ k l hkl),pair k l hkl]
  have nm (k l : Fin 4) (hkl : k≠l) : y k-y l≠0 ∧ y k+y l≠0 := by
    have hh : (y k)^2-(y l)^2≠0 := by
      rw [ys k,ys l,← Rat.cast_sub]
      exact_mod_cast pairNZ k l hkl
    rw [← show (y k-y l)*(y k+y l)=(y k)^2-(y l)^2 by ring] at hh
    exact mul_ne_zero_iff.mp hh
  have near : ∀ k, Near Q (y k) (y 0) ∨ Near Q (y k) (-(y 0)) := by
    apply near_first_of_strict_chart Q y (by norm_num) hv2 (fun k => ⟨yn k,yu k⟩)
    intro k hk
    exact ⟨(nm k 0 hk).1,(nm k 0 hk).2,by
      change 0 < v ((y k)^2-(y 0)^2)
      rw [sqOrder k 0 hk]
      exact mul_pos he (bud k 0 hk)⟩
  have qone (f : F) (hf : f≠0) (hv : v f=0) : Q f=1 := by
    have hg : (Q f).log=0 := by unfold v rawExponent at hv; omega
    rw [← exp_log (Q.ne_zero_iff.mpr hf),hg,exp_zero]
  have radical (k : Fin 4) : 2*v (z k)=e*(ai k:ℤ) := by
    have H := vrat (d k:ℚ) (by exact_mod_cast (dpos k).ne')
    rw [dval,Rat.cast_natCast,← zd k,pow_two,rawExponent_mul Q (zn k) (zn k)] at H
    change v (z k)+v (z k)=_ at H
    omega
  have sign_sq (k : Fin 4) : (signedUnit (y k) (s k))^2=(y k)^2 := by
    unfold signedUnit
    split <;> simp
  have sn : signedUnit (y i) (s i)-signedUnit (y j) (s j)≠0 ∧
      signedUnit (y i) (s i)+signedUnit (y j) (s j)≠0 := by
    have hh : (signedUnit (y i) (s i))^2-(signedUnit (y j) (s j))^2≠0 := by
      rw [sign_sq,sign_sq,ys i,ys j,← Rat.cast_sub]
      exact_mod_cast pairNZ i j hne
    rw [← show (signedUnit (y i) (s i)-signedUnit (y j) (s j))*
      (signedUnit (y i) (s i)+signedUnit (y j) (s j)) =
      (signedUnit (y i) (s i))^2-(signedUnit (y j) (s j))^2 by ring] at hh
    exact mul_ne_zero_iff.mp hh
  have H := gauged_pair_order Q y (y 0) s i j (qone 2 (by norm_num) hv2)
    (qone (y 0) (yn 0) (yu 0)) near (zn i) (zn j) he (radical i) (radical j)
    (fun k => ⟨yn k,yu k⟩) sn.1 sn.2
    (by rw [sign_sq,sign_sq]; exact sqOrder i j hne) (bud i j hne)
  have sy (k : Fin 4) : signedUnit (y k) (s k) = signedRoot x σ.val s k / z k := by
    unfold y actualGaugeRoot signedUnit signedRoot
    cases s k <;> simp [neg_div,z]
  rw [sy i,sy j,(raw_normalized_minors (zn i) (zn j)).1] at H
  rw [real]
  change (v (signedRoot x σ.val s i*z j-signedRoot x σ.val s j*z i):ℝ)/(e:ℝ)=_
  rw [H]
  have gap : (g i j:ℝ)=gapVal n p σ i j := by
    unfold g gapVal
    rw [de j,de i,show (n 4:ℤ)-n (σ.val (labelSlot j))-((n 4:ℤ)-n (σ.val (labelSlot i))) =
      (n (σ.val (labelSlot i)):ℤ)-n (σ.val (labelSlot j)) by ring]
  push_cast
  rw [gap]
  rfl

#print axioms actualWindow_hChart
end StrongRudin.FixedPivot.OddHandoff

namespace StrongRudin.FixedPivot.OddHandoff
open StrongRudin.Archimedean WithZero

/-- The actual local inputs suffice for the canonical SignedMinorInput;
no abstract order table or auxiliary arithmetic condition is assumed. -/
noncomputable def genuineSignedMinorInput {F : Type*} [Field F] [CharZero F]
    {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} (D : Lifts F n x) (R : RealOrder F)
    (Q : Valuation F ℤᵐ⁰) {p : ℕ} [Fact p.Prime] {e : ℤ}
    (he : 0 < e) (hv2 : rawExponent Q (2:F)=0)
    (vrat : ∀ r : ℚ, r≠0 → rawExponent Q (r:F)=e*padicValRat p r)
    (real : ∀ t : F, R.ν t=(rawExponent Q t:ℝ)/(e:ℝ))
    {q a : ℤ} (hq : q≠0) (hn : StrictMono n) (xp : ∀ i, 0 < x i)
    (hc : IsCoprime (x 4) q) (hit : ∀ j, (x j)^2=q*(n j:ℤ)+a)
    (nz : ∀ (σ : Pivot) s i j, i≠j → actualMinor x σ.val (D.z σ.val) s i j≠0) :
    SignedMinorInput D R p := by
  have hZ (t : ℤ) (ht : t≠0) : R.ν (t:F)=(t.natAbs.factorization p:ℝ) := by
    have hh := vrat (t:ℚ) (by exact_mod_cast ht)
    rw [Rat.cast_intCast,padicVal_rat_natAbs_factorization ht] at hh
    rw [real,hh]
    push_cast
    have hE : (e:ℝ)≠0 := by exact_mod_cast he.ne'
    exact mul_div_cancel_left₀ _ hE
  exact canonicalSignedMinorInput D R Q p (actualGaugeRoot D) nz
    (actualWindow_hNat D R Q he hv2 vrat real hq hn xp hc hit nz)
    (actualWindow_hChart D R Q he hv2 vrat real hq hn xp hc hit)
    (fun σ k s _ => actualMinor_flip_total D R hn (xp 4) hit hZ σ k s (nz σ))
    (one_pivotVP_pivot_zero hq hn xp hit hc)

#print axioms genuineSignedMinorInput
end StrongRudin.FixedPivot.OddHandoff
