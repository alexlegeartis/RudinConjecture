import StrongRudin.FixedPivotLocalJet
import Mathlib.Tactic.Ring

namespace StrongRudin.FixedPivot.FontaineSource
open FontaineBridge SpectralPaper
open scoped NumberField
noncomputable section

variable {F : Type*} [Field F] [NumberField F]
local notation "P[" v "]" => NumberFieldWeights.p v
local instance polyJetPrime (v : V F) : Fact P[v].Prime :=
  ⟨GlobalFinitePlaces.rationalPrime_prime v⟩
local instance polyJetNonunit (v : V F) : Fact (¬ IsUnit (P[v] : 𝓞_ℂ_[P[v]])) :=
  ⟨cpInt_prime_nonunit P[v]⟩
local notation "C[" v "]" => actualIntegralPresentation v
variable {v : V F} {E : Type*} [Field E] [Algebra ℚ_[P[v]] E]
variable (J : LocalJet v E)

/-- Cancel ξ only after the bracket residual was divided integrally. -/
theorem thetaH_integral_of_xi_eq (a : actualAInf v) (ha : C[v].theta a = 0)
    (w : C[v].H02) (hw : C[v].toH C[v].xi*w = C[v].toH a) :
    ‖C[v].thetaH w‖ ≤ 1 := by
  have K : a ∈ RingHom.ker C[v].theta := RingHom.mem_ker.mpr ha
  rw [actualTheta_kernel,Ideal.mem_span_singleton] at K
  obtain ⟨b,hb⟩ := K
  rw [hb,map_mul] at hw
  have H := C[v].thetaH_of_xi_mul_eq (actualXiInv_regular v) hw
  rw [H,C[v].thetaH_toH]
  exact (actualIntegralLocalLaws v).thetaIntegral b

theorem LocalJet.first_add_integral_defect {x y : E} {dx dy dz : CpAt v}
    (hx : J.IsFirst x dx) (hy : J.IsFirst y dy) (hz : J.IsFirst (x+y) dz) :
    ‖dz-dx-dy‖ ≤ 1 := by
  obtain ⟨rx,wx,ex,lx⟩ := hx
  obtain ⟨ry,wy,ey,ly⟩ := hy
  obtain ⟨rz,wz,ez,lz⟩ := hz
  let a := C[v].bracket rx+C[v].bracket ry-C[v].bracket rz
  have ha : C[v].theta a = 0 := by
    unfold a
    rw [map_sub,map_add,C[v].bracket_eval,C[v].bracket_eval,C[v].bracket_eval,map_add,sub_self]
  have eqn := lz
  rw [map_add,lx,ly] at eqn
  have hw : C[v].toH C[v].xi*(wz-wx-wy) = C[v].toH a := by
    change _ = C[v].toH (C[v].bracket rx+C[v].bracket ry-C[v].bracket rz)
    rw [map_sub,map_add]
    linear_combination -eqn
  have h := thetaH_integral_of_xi_eq a ha _ hw
  simpa only [map_sub,ez,ex,ey] using h

theorem LocalJet.first_mul_integral_defect {x y : E} {dx dy dz : CpAt v}
    (hx : J.IsFirst x dx) (hy : J.IsFirst y dy) (hz : J.IsFirst (x*y) dz) :
    ‖dz-J.emb x*dy-J.emb y*dx‖ ≤ 1 := by
  obtain ⟨rx,wx,ex,lx⟩ := hx
  obtain ⟨ry,wy,ey,ly⟩ := hy
  obtain ⟨rz,wz,ez,lz⟩ := hz
  let a := C[v].bracket rx*C[v].bracket ry-C[v].bracket rz
  let X := C[v].toH (C[v].bracket rx)
  let Y := C[v].toH (C[v].bracket ry)
  let xi := C[v].toH C[v].xi
  have hzxi : C[v].thetaH xi = 0 := by
    unfold xi
    rw [C[v].thetaH_toH,C[v].theta_xi]
  have hxi : xi*xi=0 := actualThetaH_squareZero v hzxi hzxi
  have ha : C[v].theta a = 0 := by
    unfold a
    rw [map_sub,map_mul,C[v].bracket_eval,C[v].bracket_eval,C[v].bracket_eval,map_mul,sub_self]
  have eqn : (X+xi*wx)*(Y+xi*wy) = C[v].toH (C[v].bracket rz)+xi*wz := by
    simpa only [lx,ly,lz,X,Y,xi] using (map_mul J.lift x y).symm
  have hw : xi*(wz-X*wy-Y*wx) = C[v].toH a := by
    unfold a
    rw [map_sub,map_mul]
    change _ = X*Y-C[v].toH (C[v].bracket rz)
    linear_combination -eqn + (wx*wy)*hxi
  have h := thetaH_integral_of_xi_eq a ha _ hw
  change ‖C[v].thetaH (wz-X*wy-Y*wx)‖ ≤ 1 at h
  simpa only [map_sub,map_mul,ez,ex,ey,X,Y,C[v].thetaH_toH,C[v].bracket_eval] using h

/-- The same selected first coefficient satisfies the power rule
modulo integral error on every power of an integral argument. -/
theorem LocalJet.first_pow_integral_defect
    (D : E → CpAt v) (isFirst : ∀ t, ‖J.emb t‖≤1 → J.IsFirst t (D t))
    {t : E} (ht : ‖J.emb t‖≤1) (n : ℕ) :
    ‖D (t^n) - (n:CpAt v)*J.emb t^(n-1)*D t‖ ≤ 1 := by
  have pInt (k : ℕ) : ‖J.emb (t^k)‖ ≤ 1 := by
    rw [map_pow,norm_pow]
    exact pow_le_one₀ (norm_nonneg _) ht
  induction n with
  | zero =>
    have h := J.first_padicInt_integral (1:ℤ_[P[v]])
      (by simpa using isFirst 1 (by simp))
    simpa using h
  | succ n ih =>
    have mulE := J.first_mul_integral_defect (isFirst (t^n) (pInt n)) (isFirst t ht)
      (show J.IsFirst (t^n*t) (D (t^n*t)) by
        rw [← pow_succ]; exact isFirst _ (pInt (n+1)))
    rw [← pow_succ, map_pow] at mulE
    have hm :
        ‖J.emb t*(D (t^n)-(n:CpAt v)*J.emb t^(n-1)*D t)‖ ≤ 1 := by
      rw [norm_mul]
      simpa using mul_le_mul ht ih (norm_nonneg _) (by norm_num : (0:ℝ)≤1)
    have rearr :
        D (t^(n+1)) - ((n+1:ℕ):CpAt v)*J.emb t^(n+1-1)*D t =
        (D (t^(n+1))-J.emb t^n*D t-J.emb t*D (t^n))+
        J.emb t*(D (t^n)-(n:CpAt v)*J.emb t^(n-1)*D t) := by
      cases n with
      | zero => simp
      | succ k =>
        push_cast
        rw [pow_succ (J.emb t) k]
        ring
    rw [rearr]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le mulE hm)

#print axioms LocalJet.first_pow_integral_defect
#print axioms LocalJet.first_add_integral_defect
#print axioms LocalJet.first_mul_integral_defect
end
end StrongRudin.FixedPivot.FontaineSource
