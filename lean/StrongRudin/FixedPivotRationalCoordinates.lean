import StrongRudin.FixedPivotNumberFieldHeight
import Mathlib.FieldTheory.Minpoly.Basic

namespace StrongRudin.FixedPivot
open Real Finset
noncomputable section
variable {F V : Type*} [Field F] [CharZero F]

/-- A common scalar times a primitive pair of integers. No assertion
that the containing number field has degree one. -/
structure RationalMarkCoords (a b : F) where
  num : ℤ
  den : ℤ
  num_ne : num ≠ 0
  den_ne : den ≠ 0
  diff_ne : den-num ≠ 0
  coprime : Nat.Coprime num.natAbs den.natAbs
  scale : F
  scale_ne : scale ≠ 0
  num_eq : a=scale*(num:F)
  den_eq : b=scale*(den:F)

/-- The degree is that of the mark ratio, not of the Galois envelope. -/
theorem rational_coords_of_natDegree_one {a b : F} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : b-a ≠ 0) (hdeg : (minpoly ℚ (a/b)).natDegree=1) :
    Nonempty (RationalMarkCoords a b) := by
  obtain ⟨r,hr⟩ := minpoly.natDegree_eq_one_iff.mp hdeg
  have hd : (r.den:F) ≠ 0 := by exact_mod_cast r.den_nz
  let t := b/(r.den:F)
  have ht : t ≠ 0 := div_ne_zero hb hd
  have hr' : (r.num:F)/(r.den:F)=a/b := by
    change (r:F)=a/b at hr
    rw [Rat.cast_def] at hr
    exact hr
  have hcross := (div_eq_div_iff hd hb).mp hr'
  have A : a=t*(r.num:F) := by
    dsimp [t]
    field_simp [hd]
    linear_combination -hcross
  have B : b=t*(r.den:F) := by
    dsimp [t]
    field_simp [hd]
  have nz : r.num ≠ 0 := by
    intro hz
    rw [hz,Int.cast_zero,mul_zero] at A
    exact ha A
  have dz : (r.den:ℤ) ≠ 0 := by exact_mod_cast r.den_nz
  have diff : (r.den:ℤ)-r.num ≠ 0 := by
    intro z
    have e : (r.den:F)=(r.num:F) := by exact_mod_cast sub_eq_zero.mp z
    rw [e,←A] at B
    exact hc (sub_eq_zero.mpr B)
  exact ⟨⟨r.num,r.den,nz,dz,diff,by simpa only [Int.natAbs_natCast] using r.reduced,t,ht,
    A,by simpa only [Int.cast_natCast] using B⟩⟩

namespace GlobalFinitePlaces
variable (P : GlobalFinitePlaces F V)

theorem normalized_int (v : V) (k : ℤ) (hk : k ≠ 0) :
    P.normalized v (k:F) = -(k.natAbs.factorization (P.prime v):ℝ)*log (P.prime v:ℝ) := by
  have H := P.normalized_nat v k.natAbs (Int.natAbs_pos.mpr hk)
  rcases Int.natAbs_eq k with e|e
  · have ee : k=(k.natAbs:ℤ) := by simpa only [Int.natCast_natAbs] using e
    have h : (k:F)=(k.natAbs:F) := by simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:F)) ee
    rw [h]
    exact H
  · have ee : k=-(k.natAbs:ℤ) := by simpa only [Int.natCast_natAbs] using e
    have h : (k:F)=-(k.natAbs:F) := by simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (fun z : ℤ => (z:F)) ee
    rw [h,P.normalized_neg]
    exact H

private theorem primitive_max_zero (v : V) (X Y : ℤ) (hX : X ≠ 0) (hY : Y ≠ 0)
    (cp : Nat.Coprime X.natAbs Y.natAbs) :
    max (P.normalized v (X:F)) (P.normalized v (Y:F)) = 0 := by
  let p := P.prime v
  have hp := P.isPrime v
  have L : 0 ≤ log (p:ℝ) := (P.prime_log_pos v).le
  rw [P.normalized_int v X hX,P.normalized_int v Y hY]
  change max (-(X.natAbs.factorization p:ℝ)*log (p:ℝ))
    (-(Y.natAbs.factorization p:ℝ)*log (p:ℝ)) = 0
  have nonpos (a : ℕ) : -(a:ℝ)*log (p:ℝ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (Nat.cast_nonneg a)) L
  by_cases hx : p ∣ X.natAbs
  · have hy : ¬ p ∣ Y.natAbs := by
      intro hy
      have bad : p ∣ 1 := cp.gcd_eq_one ▸ Nat.dvd_gcd hx hy
      exact hp.ne_one (Nat.dvd_one.mp bad)
    rw [Nat.factorization_eq_zero_of_not_dvd hy]
    simpa only [Nat.cast_zero,neg_zero,zero_mul] using max_eq_right (nonpos (X.natAbs.factorization p))
  · rw [Nat.factorization_eq_zero_of_not_dvd hx]
    simpa only [Nat.cast_zero,neg_zero,zero_mul] using max_eq_left (nonpos (Y.natAbs.factorization p))

private theorem min_neg_nat_mul {L : ℝ} (hL : 0 ≤ L) (a b : ℕ) :
    min (-(a:ℝ)*L) (-(b:ℝ)*L) = -(max a b:ℕ)*L := by
  rcases le_total a b with h|h
  · have h' : (a:ℝ) ≤ (b:ℝ) := by exact_mod_cast h
    rw [min_eq_right (mul_le_mul_of_nonneg_right (neg_le_neg h') hL),max_eq_right h]
  · have h' : (b:ℝ) ≤ (a:ℝ) := by exact_mod_cast h
    rw [min_eq_left (mul_le_mul_of_nonneg_right (neg_le_neg h') hL),max_eq_left h]

/-- The integer contact depth of a primitive rational pair at p. -/
def intDepthIndex (X Y : ℤ) (p : ℕ) : ℕ :=
  max (max (X.natAbs.factorization p) (Y.natAbs.factorization p))
      ((Y-X).natAbs.factorization p)

omit [CharZero F] in
private theorem depth_scale (v : V) {t a b : F}
    (ht : t ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hc : b-a ≠ 0) :
    P.markDepth v (t*a) (t*b) = P.markDepth v a b := by
  unfold markDepth
  rw [←mul_sub,P.normalized_mul v ht ha,P.normalized_mul v ht hb,P.normalized_mul v ht hc,
    max_add_add_left,min_add_add_left,min_add_add_left]
  ring

theorem rational_mark_depth_eq (v : V) {a b : F} (D : RationalMarkCoords a b) :
    P.markDepth v a b = (intDepthIndex D.num D.den (P.prime v):ℝ)*log (P.prime v:ℝ) := by
  have e : P.markDepth v a b = P.markDepth v (D.num:F) (D.den:F) :=
    (congrArg₂ (P.markDepth v) D.num_eq D.den_eq).trans
      (P.depth_scale v D.scale_ne (by exact_mod_cast D.num_ne)
        (by exact_mod_cast D.den_ne) (by exact_mod_cast D.diff_ne))
  rw [e]
  unfold markDepth
  rw [P.primitive_max_zero v D.num D.den D.num_ne D.den_ne D.coprime,←Int.cast_sub,
    P.normalized_int v _ D.num_ne,P.normalized_int v _ D.den_ne,P.normalized_int v _ D.diff_ne,
    min_neg_nat_mul (P.prime_log_pos v).le,min_neg_nat_mul (P.prime_log_pos v).le]
  unfold intDepthIndex
  ring

/-- For the actual scalar multiple of the primitive pair, its finite
logarithmic sup norm is the normalized log of the scalar. -/
theorem rational_mark_max_eq (v : V) {a b : F} (D : RationalMarkCoords a b) :
    max (P.normalized v a) (P.normalized v b) = P.normalized v D.scale := by
  rw [congrArg (P.normalized v) D.num_eq,congrArg (P.normalized v) D.den_eq,
    P.normalized_mul v D.scale_ne (by exact_mod_cast D.num_ne),
    P.normalized_mul v D.scale_ne (by exact_mod_cast D.den_ne),max_add_add_left,
    P.primitive_max_zero v _ _ D.num_ne D.den_ne D.coprime,add_zero]

end GlobalFinitePlaces
end
end StrongRudin.FixedPivot

#print axioms StrongRudin.FixedPivot.rational_coords_of_natDegree_one
#print axioms StrongRudin.FixedPivot.GlobalFinitePlaces.rational_mark_depth_eq
#print axioms StrongRudin.FixedPivot.GlobalFinitePlaces.rational_mark_max_eq
