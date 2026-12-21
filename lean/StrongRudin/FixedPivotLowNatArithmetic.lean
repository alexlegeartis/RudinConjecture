import StrongRudin.FixedPivotCanonicalSignedMinor
import Mathlib.NumberTheory.Padics.PadicVal.Basic

namespace StrongRudin.FixedPivot.OddHandoff
open StrongRudin.Archimedean WithZero

/-- On the selected odd place, if an incident distance has order one,
then the corresponding root is a unit (after the pivot is known a unit). -/
theorem marked_root_unit {p : ℕ} [Fact p.Prime] {q b x D : ℤ}
    (hq : q ≠ 0) (hb : b ≠ 0) (hx : x ≠ 0)
    (hu : padicValInt p b=0) (hD : padicValInt p D=1)
    (hsq : x^2=b^2-q*D) : padicValInt p x=0 := by
  have hDn : D≠0 := fun h => by simp [h] at hD
  have hB : padicValRat p ((b:ℚ)^2)=0 := by
    rw [padicValRat.pow,padicValRat.of_int,hu,Nat.cast_zero,mul_zero]
  have hT : 0 < padicValRat p (-(q:ℚ)*(D:ℚ)) := by
    rw [padicValRat.mul (by exact_mod_cast neg_ne_zero.mpr hq) (by exact_mod_cast hDn),
      padicValRat.neg,padicValRat.of_int,padicValRat.of_int,hD]
    omega
  have hh : (x:ℚ)^2=(b:ℚ)^2+(-(q:ℚ))*(D:ℚ) := by
    exact_mod_cast (show x^2=b^2+(-q)*D by linarith only [hsq])
  have he := padicValRat.add_eq_of_lt (p:=p)
    (q := (b:ℚ)^2) (r := -(q:ℚ)*(D:ℚ))
    (by rw [← hh]; exact pow_ne_zero _ (by exact_mod_cast hx))
    (pow_ne_zero _ (by exact_mod_cast hb))
    (mul_ne_zero (neg_ne_zero.mpr (by exact_mod_cast hq)) (by exact_mod_cast hDn))
    (by rw [hB]; exact hT)
  rw [← hh,padicValRat.pow,padicValRat.of_int,hB] at he
  omega

/-- Actual low-r signed exponents are natural after normalization;
this uses only multiplicativity, the odd minimum law and the
signed-pair total. The mixed case is forced to have zero g and u. -/
theorem low_pair_raw_natural {F : Type*} [Field F] (V : Valuation F ℤᵐ⁰)
    {e : ℤ} (he : 0 < e) (h2 : (2:F)≠0) (hv2 : rawExponent V (2:F)=0)
    {xi xj zi zj : F} (hxi : xi≠0) (hxj : xj≠0) (hzi : zi≠0) (hzj : zj≠0)
    (hm : xi*zj-xj*zi≠0) (hp : xi*zj+xj*zi≠0)
    {u g ai aj hi hj : ℕ}
    (hc : ai+aj≤1)
    (hvi : rawExponent V xi=e*(hi:ℤ)) (hvj : rawExponent V xj=e*(hj:ℤ))
    (hzi' : 2*rawExponent V zi=e*(ai:ℤ)) (hzj' : 2*rawExponent V zj=e*(aj:ℤ))
    (hT : rawExponent V (xi*zj-xj*zi)+rawExponent V (xi*zj+xj*zi)=e*(2*(u:ℤ)+g))
    (hmi : ai=1 → u=0 ∧ g=0 ∧ hi=0)
    (hmj : aj=1 → u=0 ∧ g=0 ∧ hj=0) :
    ∃ k : ℕ, rawExponent V (xi*zj-xj*zi)=e*(k:ℤ) := by
  let A := xi*zj
  let B := xj*zi
  let X := rawExponent V (A-B)
  let Y := rawExponent V (A+B)
  have va : rawExponent V A=e*(hi:ℤ)+rawExponent V zj := by
    rw [rawExponent_mul V hxi hzj,hvi]
  have vb : rawExponent V B=e*(hj:ℤ)+rawExponent V zi := by
    rw [rawExponent_mul V hxj hzi,hvj]
  have hmn : min X Y = min (rawExponent V A) (rawExponent V B) :=
    signed_min_exact V h2 hv2 (mul_ne_zero hxi hzj) (mul_ne_zero hxj hzi) hm hp
  change X+Y=_ at hT
  change ∃ k : ℕ, X=e*(k:ℤ)
  by_cases ia : ai=0
  · have vzi : rawExponent V zi=0 := by simp [ia] at hzi'; omega
    by_cases ja : aj=0
    · have vzj : rawExponent V zj=0 := by simp [ja] at hzj'; omega
      rw [vzi,add_zero] at vb
      rw [vzj,add_zero] at va
      have hd := signed_exponents_integral (show e ∣ rawExponent V A from ⟨hi,va⟩)
        (show e ∣ rawExponent V B from ⟨hj,vb⟩) hmn (show e ∣ X+Y from ⟨_,hT⟩)
      have hv : 0 ≤ X := by
        have hz : 0 ≤ min X Y := by rw [hmn,va,vb]; positivity
        exact hz.trans (min_le_left _ _)
      obtain ⟨k,hk⟩ := hd.1
      have hk0 : 0 ≤ k := by
        by_contra! h
        have h' := mul_neg_of_pos_of_neg he h
        omega
      exact ⟨k.toNat,by simpa [Int.toNat_of_nonneg hk0] using hk⟩
    · have j1 : aj=1 := by omega
      obtain ⟨huz,hgz,hjz⟩ := hmj j1
      have ht : X+Y=0 := by simp [huz,hgz] at hT; exact hT
      have B0 : rawExponent V B=0 := by simp [hjz,vzi] at vb; exact vb
      have A0 : 0 ≤ rawExponent V A := by
        have hz : 0 ≤ rawExponent V zj := by rw [j1] at hzj'; norm_num at hzj'; omega
        rw [va]; positivity
      have hzero : X=0 := by
        rw [B0,min_eq_right A0] at hmn
        have hX := min_le_left X Y
        have hY := min_le_right X Y
        omega
      exact ⟨0,by simp [hzero]⟩
  · have i1 : ai=1 := by omega
    have ja : aj=0 := by omega
    have vzj : rawExponent V zj=0 := by simp [ja] at hzj'; omega
    obtain ⟨huz,hgz,hiz⟩ := hmi i1
    have ht : X+Y=0 := by simp [huz,hgz] at hT; exact hT
    have A0 : rawExponent V A=0 := by simp [hiz,vzj] at va; exact va
    have B0 : 0 ≤ rawExponent V B := by
      have hz : 0 ≤ rawExponent V zi := by rw [i1] at hzi'; norm_num at hzi'; omega
      rw [vb]; positivity
    have hzero : X=0 := by
      rw [A0,min_eq_left B0] at hmn
      have hX := min_le_left X Y
      have hY := min_le_right X Y
      omega
    exact ⟨0,by simp [hzero]⟩

theorem mixed_gap_unit {p : ℕ} [Fact p.Prime] {D E : ℤ}
    (hD : padicValInt p D=1) (hE : padicValInt p E=0)
    (hEn : E≠0) (hd : E-D≠0) : padicValRat p ((E:ℚ)-(D:ℚ))=0 := by
  have hDn : D≠0 := fun h => by simp [h] at hD
  rw [sub_eq_add_neg, padicValRat.add_eq_of_lt (by exact_mod_cast (show E+-D≠0 by rwa [← sub_eq_add_neg]))
    (by exact_mod_cast hEn) (neg_ne_zero.mpr (by exact_mod_cast hDn))
    (by rw [padicValRat.neg,padicValRat.of_int,padicValRat.of_int,hD,hE]; norm_num),
    padicValRat.of_int,hE,Nat.cast_zero]

/-- For the actual integer roots and radicals, the minimal-budget
minor quotient has an exact nonnegative integral order. -/
theorem actual_low_pair_natural {F : Type*} [Field F] [CharZero F]
    (V : Valuation F ℤᵐ⁰) {p : ℕ} [Fact p.Prime] {e : ℤ}
    (he : 0 < e) (hv2 : rawExponent V (2:F)=0)
    (vrat : ∀ r : ℚ, r≠0 → rawExponent V (r:F)=e*padicValRat p r)
    {q b xi xj Di Dj : ℤ} (hq : q≠0) (hb : b≠0) (hc : IsCoprime b q)
    (hxi : xi≠0) (hxj : xj≠0) (hi : Di≠0) (hj : Dj≠0) (hg : Dj-Di≠0)
    (hI : xi^2=b^2-q*Di) (hJ : xj^2=b^2-q*Dj)
    {zi zj : F} (hzI : zi^2=(Di:F)) (hzJ : zj^2=(Dj:F))
    (low : padicValInt p Di+padicValInt p Dj≤1)
    (hm : (xi:F)*zj-(xj:F)*zi≠0) (hp : (xi:F)*zj+(xj:F)*zi≠0) :
    ∃ k : ℕ, rawExponent V ((xi:F)*zj-(xj:F)*zi)=e*(k:ℤ) := by
  have nz1 : (xi:F)≠0 := by exact_mod_cast hxi
  have nz2 : (xj:F)≠0 := by exact_mod_cast hxj
  have nz3 : zi≠0 := fun h => by rw [h,zero_pow (by decide)] at hzI; exact hi (by exact_mod_cast hzI.symm)
  have nz4 : zj≠0 := fun h => by rw [h,zero_pow (by decide)] at hzJ; exact hj (by exact_mod_cast hzJ.symm)
  have vZ (t : ℤ) (ht : t≠0) : rawExponent V (t:F)=e*padicValInt p t := by
    have h := vrat (t:ℚ) (by exact_mod_cast ht)
    simpa only [Rat.cast_intCast,padicValRat.of_int] using h
  have rD : (zi:F)^2 = ((Di:ℚ):F) := by simpa using hzI
  have rE : (zj:F)^2 = ((Dj:ℚ):F) := by simpa using hzJ
  have vD : 2*rawExponent V zi=e*padicValInt p Di := by
    simpa only [pow_two,rawExponent_mul V nz3 nz3,two_mul] using congrArg (rawExponent V) hzI |>.trans (vZ Di hi)
  have vE : 2*rawExponent V zj=e*padicValInt p Dj := by
    simpa only [pow_two,rawExponent_mul V nz4 nz4,two_mul] using congrArg (rawExponent V) hzJ |>.trans (vZ Dj hj)
  have rI : (xi:F)^2=(( (b:ℚ)^2-(q:ℚ)*(Di:ℚ)):F) := by push_cast; exact_mod_cast hI
  have rJ : (xj:F)^2=(( (b:ℚ)^2-(q:ℚ)*(Dj:ℚ)):F) := by push_cast; exact_mod_cast hJ
  have H := raw_pair_total_actual V vrat (q := (q:ℚ)) (show (b:ℚ)≠0 by exact_mod_cast hb)
    (by exact_mod_cast hg : (Dj:ℚ)-(Di:ℚ)≠0) rD rE (by simpa using rI) (by simpa using rJ) hm hp
  rw [← Int.cast_sub, padicValRat.of_int,padicValRat.of_int] at H
  apply low_pair_raw_natural V he (by norm_num) hv2 nz1 nz2 nz3 nz4 hm hp low
    (vZ xi hxi) (vZ xj hxj) vD vE H
  · intro hAi
    have hAj : padicValInt p Dj=0 := by omega
    have hu := pivot_val_zero_of_dist_one hq hb hxi hAi hc hI
    have hg' := mixed_gap_unit hAi hAj hj hg
    rw [← Int.cast_sub,padicValRat.of_int] at hg'
    exact ⟨hu,by exact_mod_cast hg',marked_root_unit hq hb hxi hu hAi hI⟩
  · intro hAj
    have hAi : padicValInt p Di=0 := by omega
    have hu := pivot_val_zero_of_dist_one hq hb hxj hAj hc hJ
    have hg' := mixed_gap_unit hAj hAi hi (sub_ne_zero.mpr (sub_ne_zero.mp hg).symm)
    rw [← Int.cast_sub,padicValRat.of_int] at hg'
    exact ⟨hu,by
      rw [show Dj-Di=-(Di-Dj) by ring]
      have hge : padicValInt p (Di-Dj)=0 := by exact_mod_cast hg'
      simpa only [padicValInt,Int.natAbs_neg] using hge,
      marked_root_unit hq hb hxj hu hAj hJ⟩

#print axioms actual_low_pair_natural
end StrongRudin.FixedPivot.OddHandoff
