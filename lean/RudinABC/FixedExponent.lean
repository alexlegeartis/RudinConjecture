import RudinABC.PinnedDeepMind
import Mathlib.Algebra.Order.Floor.Ring


namespace RudinABC

/-- A single real-exponent instance of (1) from the preprint. -/
def abcAtRealExponent (ε : ℝ) : Prop :=
  ∃ C : ℝ, 0<C ∧ ∀ a b c : ℕ,
    0<a → 0<b → 0<c → ({a,b,c} : Set ℕ).Pairwise Nat.Coprime → a+b=c →
    (c:ℝ) ≤ C*(radical (a*b*c):ℝ)^(1+ε)

/-- A rational exponent strictly below 4/3 suffices to clear the ABC inequality
with integer powers, with no particular denominator fixed in advance. -/
theorem integer_power_abc_of_real {ε : ℝ} (he : 0<ε) (hlt : ε<1/3)
    (hABC : abcAtRealExponent ε) :
    ∃ K s t : ℕ, 0<K ∧ 3*t<4*s ∧ ∀ a b c : ℕ,
      0<a → 0<b → 0<c → ({a,b,c} : Set ℕ).Pairwise Nat.Coprime →
      a+b=c → c^s ≤ K*(radical (a*b*c))^t := by
  obtain ⟨C,hC,hABC⟩ := hABC
  let δ : ℝ := 1/3-ε
  have hd : 0<δ := sub_pos.mpr hlt
  obtain ⟨s,hs⟩ := exists_nat_gt (1/δ)
  have hsδ : 1<(s:ℝ)*δ := (div_lt_iff₀ hd).mp hs
  have hr : 0 ≤ (1+ε)*(s:ℝ) := by positivity
  let t := ⌈(1+ε)*(s:ℝ)⌉₊
  have htlo : (1+ε)*(s:ℝ) ≤ (t:ℝ) := Nat.le_ceil _
  have hthi : (t:ℝ) < (1+ε)*(s:ℝ)+1 := Nat.ceil_lt_add_one hr
  have hst : 3*t<4*s := by
    have h : (3:ℝ)*t < (4:ℝ)*s := by dsimp [δ] at hsδ; nlinarith only [hthi,hsδ]
    exact_mod_cast h
  obtain ⟨K,hK⟩ := exists_nat_ge (C^s)
  have hKp : 0<K := by exact_mod_cast (pow_pos hC s).trans_le hK
  refine ⟨K,s,t,hKp,hst,?_⟩
  intro a b c ha hb hc hcop hh
  let R : ℝ := radical (a*b*c)
  have hR : 1 ≤ R := by
    have h : 1 ≤ radical (a*b*c) := radical_pos _
    dsimp only [R]
    exact_mod_cast h
  have hR₀ := (show (0:ℝ)≤1 by norm_num).trans hR
  have hcp := pow_le_pow_left₀ (Nat.cast_nonneg c : (0:ℝ) ≤ c) (hABC a b c ha hb hc hcop hh) s
  change (c:ℝ)^s ≤ (C*R^(1+ε))^s at hcp
  have hpow : (R^(1+ε))^s ≤ R^t := by
    rw [←Real.rpow_natCast _ s,←Real.rpow_mul hR₀,←Real.rpow_natCast R t]
    exact Real.rpow_le_rpow_of_exponent_le hR htlo
  rw [mul_pow] at hcp
  have hfinal := hcp.trans (mul_le_mul hK hpow (pow_nonneg (Real.rpow_nonneg hR₀ _) s)
    (Nat.cast_nonneg K))
  dsimp [R] at hfinal
  exact_mod_cast hfinal

end RudinABC
namespace RudinABC

theorem power_radical_eq_factor_radical (n : ℕ) : radical n = UniqueFactorizationMonoid.radical n := by
  rw [Nat.radical_eq_prod_primeFactors]
  rfl

private theorem power_pairwise_coprime_add {a b : ℕ} (h : Nat.Coprime a b) :
    ({a,b,a+b} : Set ℕ).Pairwise Nat.Coprime := by
  have hac : Nat.Coprime a (a+b) := Nat.coprime_self_add_right.2 h
  have hbc : Nat.Coprime b (a+b) := Nat.coprime_add_self_right.2 h.symm
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals
    first
    | exact (hxy rfl).elim
    | exact h
    | exact h.symm
    | exact hac
    | exact hac.symm
    | exact hbc
    | exact hbc.symm

/-- The preprint's gcd divides the coefficient product because at most one
of its paired factors can contain a given prime. The proof uses the stronger
two-coefficient divisibility and then includes the third. -/
private theorem power_quartic_gcd_dvd (c₁ c₂ c₃ P₁ P₂ : ℕ) (hP : Nat.Coprime P₁ P₂) :
    Nat.gcd (c₁*P₁^4) (c₂*P₂^4) ∣ c₁*c₂*c₃ := by
  let G := Nat.gcd (c₁*P₁^4) (c₂*P₂^4)
  have h₁ : G ∣ (c₁*c₂)*P₁^4 := by
    rw [show (c₁*c₂)*P₁^4 = (c₁*P₁^4)*c₂ by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_left ..) _
  have h₂ : G ∣ (c₁*c₂)*P₂^4 := by
    rw [show (c₁*c₂)*P₂^4 = (c₂*P₂^4)*c₁ by ring]
    exact dvd_mul_of_dvd_left (Nat.gcd_dvd_right ..) _
  have h := Nat.dvd_gcd h₁ h₂
  have hh : Nat.Coprime (P₁^4) (P₂^4) := (hP.pow_left 4).pow_right 4
  rw [Nat.gcd_mul_left, hh.gcd_eq_one, Nat.mul_one] at h
  exact dvd_mul_of_dvd_left h c₃

/-- The quartic bound for an arbitrary cleared exponent t/s below 4/3. -/
theorem quartic_bound_of_abc_power (K s t : ℕ) (hst : 3*t < 4*s)
    (hABC : ∀ a b c : ℕ,
      0 < a → 0 < b → 0 < c → ({a,b,c} : Set ℕ).Pairwise Nat.Coprime →
      a+b=c → c^s ≤ K*(radical (a*b*c))^t)
    (N c₁ c₂ c₃ P₁ P₂ P₃ : ℕ)
    (hc₁ : 0<c₁) (hc₂ : 0<c₂) (hc₃ : 0<c₃)
    (hp₁ : 0<P₁) (hp₂ : 0<P₂) (hp₃ : 0<P₃)
    (hcs₁ : c₁ ≤ N^20) (hcs₂ : c₂ ≤ N^20) (hcs₃ : c₃ ≤ N^20)
    (hP : Nat.Coprime P₁ P₂)
    (hquartic : c₁*P₁^4+c₂*P₂^4 = c₃*P₃^4) :
    max P₁ (max P₂ P₃) ≤ K*N^(60*(s+t)) := by
  let A := c₁*P₁^4
  let B := c₂*P₂^4
  let C := c₃*P₃^4
  let G := A.gcd B
  let a := A/G
  let b := B/G
  let c := C/G
  let M := max P₁ (max P₂ P₃)
  let cp := c₁*c₂*c₃
  let pp := P₁*P₂*P₃
  have hA : 0<A := by positivity
  have hB : 0<B := by positivity
  have hC : 0<C := by positivity
  have hG : 0<G := Nat.gcd_pos_of_pos_left _ hA
  have hM : 0<M := hp₁.trans_le (le_max_left _ _)
  have hGa : a*G=A := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hGb : b*G=B := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have heq : A+B=C := hquartic
  have hcDvd : G ∣ C := by
    rw [← heq]
    exact Nat.dvd_add (Nat.gcd_dvd_left A B) (Nat.gcd_dvd_right A B)
  have hGc : c*G=C := Nat.div_mul_cancel hcDvd
  have hsum : a+b=c := by
    apply Nat.eq_of_mul_eq_mul_right hG
    simpa only [Nat.add_mul,hGa,hGb,hGc] using hquartic
  have ha : 0<a := by
    by_contra! h
    have he : a=0 := Nat.eq_zero_of_le_zero h
    simp only [he,zero_mul] at hGa
    omega
  have hb : 0<b := by
    by_contra! h
    have he : b=0 := Nat.eq_zero_of_le_zero h
    simp only [he,zero_mul] at hGb
    omega
  have hc : 0<c := by omega
  have hcop : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hG
  have hABC' : c^s ≤ K*(radical (a*b*c))^t := by
    apply hABC _ _ _ ha hb hc
    · rw [← hsum]
      exact power_pairwise_coprime_add hcop
    · exact hsum
  have hcp : cp ≤ N^60 := by
    calc
      cp ≤ N^20*N^20*N^20 := Nat.mul_le_mul (Nat.mul_le_mul hcs₁ hcs₂) hcs₃
      _ = _ := by ring
  have hGbd : G ≤ N^60 :=
    (Nat.le_of_dvd (by positivity : 0<cp) (power_quartic_gcd_dvd c₁ c₂ c₃ P₁ P₂ hP)).trans hcp
  have hpp : pp ≤ M^3 := by
    have h₁ : P₁ ≤ M := le_max_left _ _
    have h₂ : P₂ ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have h₃ : P₃ ≤ M := (le_max_right _ _).trans (le_max_right _ _)
    calc
      pp ≤ M*M*M := Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
      _ = _ := by ring
  have hd : a*b*c ∣ A*B*C := mul_dvd_mul (mul_dvd_mul ⟨G,hGa.symm⟩ ⟨G,hGb.symm⟩) ⟨G,hGc.symm⟩
  have hr : radical (a*b*c) ∣ radical (A*B*C) := by
    rw [power_radical_eq_factor_radical, power_radical_eq_factor_radical]
    exact UniqueFactorizationMonoid.radical_dvd_radical hd (by positivity)
  have hr2 : radical (A*B*C) ∣ cp*pp := by
    have hprod : A*B*C = cp*pp^4 := by dsimp [A,B,C,cp,pp]; ring
    rw [hprod, power_radical_eq_factor_radical]
    apply dvd_trans (UniqueFactorizationMonoid.radical_mul_dvd (a := cp) (b := pp^4))
    rw [UniqueFactorizationMonoid.radical_pow _ (by decide : (4:ℕ)≠0)]
    exact mul_dvd_mul UniqueFactorizationMonoid.radical_dvd_self UniqueFactorizationMonoid.radical_dvd_self
  have hrad : radical (a*b*c) ≤ N^60*M^3 := by
    exact (Nat.le_of_dvd (by positivity : 0<cp*pp) (hr.trans hr2)).trans (Nat.mul_le_mul hcp hpp)
  have h₁ : P₁^4 ≤ C := by
    have h := Nat.mul_le_mul_right (P₁^4) (show 1≤c₁ by omega)
    dsimp [C]
    rw [one_mul] at h
    omega
  have h₂ : P₂^4 ≤ C := by
    have h := Nat.mul_le_mul_right (P₂^4) (show 1≤c₂ by omega)
    dsimp [C]
    rw [one_mul] at h
    omega
  have h₃ : P₃^4 ≤ C := by
    have h := Nat.mul_le_mul_right (P₃^4) (show 1≤c₃ by omega)
    simpa [C] using h
  have hMC : M^4 ≤ C := by
    unfold M
    rcases le_total P₁ (max P₂ P₃) with hh|hh
    · rw [max_eq_right hh]
      rcases le_total P₂ P₃ with hh'|hh'
      · simpa [max_eq_right hh'] using h₃
      · simpa [max_eq_left hh'] using h₂
    · simpa [max_eq_left hh] using h₁
  have he : 3*t+1 ≤ 4*s := by omega
  have hfinal : M^(3*t+1) ≤ K*N^(60*(s+t))*M^(3*t) := calc
    _ ≤ M^(4*s) := Nat.pow_le_pow_right hM he
    _ = (M^4)^s := by rw [pow_mul]
    _ ≤ C^s := Nat.pow_le_pow_left hMC s
    _ = c^s*G^s := by rw [← hGc,mul_pow]
    _ ≤ (K*(radical (a*b*c))^t)*(N^60)^s :=
      Nat.mul_le_mul hABC' (Nat.pow_le_pow_left hGbd s)
    _ ≤ (K*(N^60*M^3)^t)*(N^60)^s :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hrad t))
    _ = _ := by rw [mul_pow,←pow_mul,←pow_mul,←pow_mul,Nat.mul_add,pow_add]; ring
  have hlast : M*M^(3*t) ≤ (K*N^(60*(s+t)))*M^(3*t) := by
    simpa only [pow_succ, mul_comm (M^(3*t)) M] using hfinal
  exact Nat.le_of_mul_le_mul_right hlast (by positivity)

end RudinABC

namespace RudinABC.Circle
variable {N : ℕ} {q a : ℤ} (c : Circle N q a)

/-- Equation (9) uniformly across the five quartets and three pairings. -/
theorem pairing_polynomial_power (M : c.Minors) (hq : 0<q) (hc : IsCoprime a q)
    (K s t : ℕ) (hst : 3*t < 4*s) (hABC : ∀ a b c : ℕ,
      0 < a → 0 < b → 0 < c → ({a,b,c} : Set ℕ).Pairwise Nat.Coprime →
      a+b=c → c^s ≤ K*(radical (a*b*c))^t) (o : Fin 5) (r : Fin 3) :
    c.pairingProduct o r ≤ K*N^(60*(s+t)) := by
  obtain ⟨C,hC,hqE⟩ := c.exists_quartic M hq hc o
  have hb := quartic_bound_of_abc_power K s t hst hABC N (C 0) (C 1) (C 2)
    (c.pairingProduct o 0) (c.pairingProduct o 1) (c.pairingProduct o 2)
    (hC 0).1 (hC 1).1 (hC 2).1 (c.pairingProduct_pos o 0)
    (c.pairingProduct_pos o 1) (c.pairingProduct_pos o 2)
    (hC 0).2 (hC 1).2 (hC 2).2
    (c.pairingProducts_coprime o (by decide : (0:Fin 3)≠1)) hqE
  apply le_trans _ hb
  fin_cases r
  · exact le_max_left _ _
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

include c in
/-- The common difference is polynomially bounded as soon as the five
same-sum representations exist. This completes the exact §§2–5 chain. -/
theorem q_polynomial_power (hq : 0<q) (hc : IsCoprime a q)
    (K s t : ℕ) (hK : 0<K) (hst : 3*t < 4*s)
    (hABC : ∀ a b c : ℕ, 0<a → 0<b → 0<c → ({a,b,c} : Set ℕ).Pairwise Nat.Coprime →
      a+b=c → c^s ≤ K*(radical (a*b*c))^t) :
    q.natAbs ≤ K^30*N^(30*(60*(s+t))+15) := by
  classical
  have hN : 0<N := (c.dPos 0).trans (c.dLt 0)
  have hKR : 0<(K:ℝ) := by exact_mod_cast hK
  have hNR : 0<(N:ℝ) := by exact_mod_cast hN
  let M := c.allMinors hq hc
  let w := fun p : ℕ => (c.exponent p:ℝ)*Real.log (p:ℝ)
  have hw : ∀ p∈c.splitSupport, 0≤w p := by
    intro p hp
    exact mul_nonneg (by positivity) (Real.log_nonneg
      (by exact_mod_cast ((Finset.mem_filter.1 hp).2.1).one_lt.le))
  have hW : (∑ p ∈ c.splitSupport, w p) ≤ Real.log (c.S.natAbs:ℝ) := c.total_split_weight_le
  have hpair (ij : Fin 5×Fin 5) (hij : ij∈edges) :
      Real.log (c.S.natAbs:ℝ)/2-3*Real.log (N:ℝ)/2 ≤
        separationWeight c.splitSupport c.primeCut w ij :=
    c.separation_lower hq hc ⟨ij,hij⟩ (M ⟨ij,hij⟩) hN
  have hquartet (o : Fin 5) (r : Fin 3) :
      pairingWeight c.splitSupport c.primeCut w o r ≤ Real.log (K:ℝ)+((60*(s+t):ℕ):ℝ)*Real.log (N:ℝ) := by
    rw [← c.pairingProduct_log]
    have h := Real.log_le_log (show 0<(c.pairingProduct o r:ℝ) by exact_mod_cast c.pairingProduct_pos o r)
      (show (c.pairingProduct o r:ℝ)≤(K:ℝ)*(N:ℝ)^(60*(s+t)) by
        exact_mod_cast c.pairing_polynomial_power M hq hc K s t hst hABC o r)
    rw [Real.log_mul hKR.ne' (pow_ne_zero _ hNR.ne'),Real.log_pow] at h
    exact h
  have hlog := weighted_cut_bound c.splitSupport c.primeCut w
    (Real.log (c.S.natAbs:ℝ)) (Real.log (N:ℝ))
    (Real.log (K:ℝ)+((60*(s+t):ℕ):ℝ)*Real.log (N:ℝ)) hw hW hpair hquartet
  have hlog' : Real.log (c.S.natAbs:ℝ) ≤ Real.log ((K:ℝ)^30*(N:ℝ)^(30*(60*(s+t))+15)) := by
    rw [Real.log_mul (pow_ne_zero _ hKR.ne') (pow_ne_zero _ hNR.ne'),Real.log_pow,Real.log_pow]
    push_cast at hlog ⊢
    norm_num at hlog ⊢
    linarith
  have hExp := Real.exp_le_exp.mpr hlog'
  rw [Real.exp_log (by exact_mod_cast c.S_natPos),Real.exp_log (by positivity)] at hExp
  have hSq : c.S.natAbs≤K^30*N^(30*(60*(s+t))+15) := by exact_mod_cast hExp
  apply le_trans _ hSq
  have hqD : q ≤ q*(c.d 0:ℤ) := by
    have hD : 1≤(c.d 0:ℤ) := by exact_mod_cast (c.dPos 0)
    have he := mul_le_mul_of_nonneg_left hD hq.le
    simpa only [mul_one] using he
  have hDS : q*(c.d 0:ℤ) ≤ c.S := by
    rw [← c.diff_eq]
    linarith [c.norm_eq 0,sq_nonneg (c.y 0)]
  have hf : (q.natAbs:ℤ) ≤ (c.S.natAbs:ℤ) := by
    rw [Int.natAbs_of_nonneg hq.le,Int.natAbs_of_nonneg c.SPos.le]
    exact hqD.trans hDS
  exact_mod_cast hf


end RudinABC.Circle
namespace RudinABC

open Filter Asymptotics

/-- Preprint Theorem 1 at any fixed `0<ε<1/3`: the uniform all-integer bound. -/
theorem uniformIntegerRudin_of_abcAtReal {ε : ℝ} (he : 0<ε) (hlt : ε<1/3) (h : abcAtRealExponent ε) : UniformIntegerRudin := by
  obtain ⟨K,s,t,hK,hst,hABC⟩ := integer_power_abc_of_real he hlt h
  let A := K^30
  obtain ⟨B,hB⟩ : ∃ B : ℕ, B = 30*(60*(s+t))+15 := ⟨_,rfl⟩
  obtain ⟨G,hG⟩ : ∃ G : ℕ, growthConstant A B = G := ⟨_,rfl⟩
  let C : ℝ := 70+4*(G:ℝ)
  have hA : 0<A := Nat.pow_pos hK
  have hC : 0<C := by dsimp [C]; positivity
  have primitive (N : ℕ) (q a : ℤ) (hq : 0<q) (hc : IsCoprime a q) :
      (QZ N q a:ℝ) ≤ C*Real.sqrt (N:ℝ) := by
    by_cases hN : N=0
    · subst N
      simp [QZ,squareIndices]
    · have hNpos : 0<N := Nat.pos_of_ne_zero hN
      have hSR : 1≤Real.sqrt (N:ℝ) :=
        (Real.le_sqrt (by norm_num) (by positivity)).2 (by
          norm_num
          exact_mod_cast hNpos)
      let m := (positiveSquareIndices N q a).card
      have hQ := QZ_le_positive_add_one N q a hq.ne'
      have hQR : (QZ N q a:ℝ) ≤ (m:ℝ)+1 := by exact_mod_cast hQ
      by_cases hbig : 25*N<m^2
      · obtain ⟨circle⟩ := exists_circle N q a hbig
        have hpoly : q.natAbs≤A*N^B := by
          rw [hB]
          exact circle.q_polynomial_power hq hc K s t hK hst hABC
        have hcount := positive_count_of_polynomial A B N q a hA hNpos hq hc hpoly
        rw [hG] at hcount
        change (m:ℝ) ≤ _ at hcount
        unfold C
        nlinarith
      · have hsmall : (m:ℝ)≤5*Real.sqrt (N:ℝ) := by
          have hn : m^2≤25*N := le_of_not_gt hbig
          apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ)≠0) (by positivity)
          rw [mul_pow,Real.sq_sqrt (by positivity : 0≤(N:ℝ)),show (5:ℝ)^2=25 by norm_num]
          exact_mod_cast hn
        have hh : (QZ N q a:ℝ)≤6*Real.sqrt (N:ℝ) := by linarith
        apply hh.trans
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
        dsimp [C]
        linarith [Nat.cast_nonneg (α := ℝ) G]
  have positive (N : ℕ) (q a : ℤ) (hq : 0<q) :
      (QZ N q a:ℝ)≤C*Real.sqrt (N:ℝ) := by
    by_cases hn : (squareIndices N q a).Nonempty
    · obtain ⟨L,Q,A₀,hL,hQ,hcop,hcount⟩ := normalize_positive N q a hq hn
      rw [hcount]
      apply (primitive L Q A₀ hQ hcop).trans
      exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hL)) hC.le
    · have he := Finset.not_nonempty_iff_eq_empty.1 hn
      unfold QZ
      rw [he,Finset.card_empty,Nat.cast_zero]
      exact mul_nonneg hC.le (Real.sqrt_nonneg _)
  refine ⟨C,hC,?_⟩
  intro N q a hq
  rcases lt_or_gt_of_ne hq with hqneg|hqpos
  · rw [← reverse_QZ N q a]
    exact positive _ _ _ (neg_pos.2 hqneg)
  · exact positive _ _ _ hqpos


/-- The exact same ordinary Rudin Big-O formulation, under one arbitrary
fixed real exponent below 4/3 in the positive-triple abc inequality. -/
theorem rudin_of_abcAtReal {ε : ℝ} (he : 0<ε) (hlt : ε<1/3)
    (h : abcAtRealExponent ε) :
    (fun N : ℕ => (Upstream.Qmax N:ℝ)) =O[atTop] fun N : ℕ => Real.sqrt N :=
  Upstream.bigO_of_uniform_integer (uniformIntegerRudin_of_abcAtReal he hlt h)

/-- The finite-exceptions statement at this fixed exponent supplies a uniform
constant for the same real-exponent inequality. -/
theorem abcAtReal_of_finite {ε : ℝ} (he : 0<ε) (hF : (ABCExceptions ε).Finite) :
    abcAtRealExponent ε := by
  classical
  let F := hF.toFinset
  let K : ℕ := 1+∑ t ∈ F, t.2.2
  have hK : (1:ℝ) ≤ (K:ℝ) := by
    exact_mod_cast (by simp [K] : 1≤K)
  refine ⟨K,by linarith,?_⟩
  intro a b c ha hb hc hcop hh
  have hre : (1:ℝ) ≤ (radical (a*b*c):ℝ) := by
    exact_mod_cast (radical_pos (a*b*c))
  have hrp : (1:ℝ) ≤ (radical (a*b*c):ℝ)^(1+ε) := Real.one_le_rpow hre (by positivity)
  by_cases hmem : (a,b,c) ∈ ABCExceptions ε
  · have hFmem : (a,b,c) ∈ F := by simpa [F] using hmem
    have hsum : c ≤ ∑ t ∈ F, t.2.2 := Finset.single_le_sum
      (f := fun t : ℕ × ℕ × ℕ => t.2.2) (fun _ _ => Nat.zero_le _) hFmem
    have hcK : (c:ℝ) ≤ (K:ℝ) := by exact_mod_cast hsum.trans (by simp [K])
    have hm : (K:ℝ)*1 ≤ (K:ℝ)*(radical (a*b*c):ℝ)^(1+ε) :=
      mul_le_mul_of_nonneg_left hrp (by positivity)
    rw [mul_one] at hm
    exact hcK.trans hm
  · have h : (c:ℝ) ≤ (radical (a*b*c):ℝ)^(1+ε) := by
      exact le_of_not_gt (fun h => hmem ⟨ha,hb,hc,hcop,hh,h⟩)
    have hm : (1:ℝ)*(radical (a*b*c):ℝ)^(1+ε) ≤ (K:ℝ)*(radical (a*b*c):ℝ)^(1+ε) :=
      mul_le_mul_of_nonneg_right hK (by positivity)
    rw [one_mul] at hm
    exact h.trans hm

/-- The pinned DeepMind Qmax conclusion from finite exceptions at just one
specified positive exponent ε<1/3. -/
theorem formalConjectures_fixed_exponent_abc_implies_rudin
    {ε : ℝ} (he : 0<ε) (hlt : ε<1/3)
    (h : {(a, b, c) : ℕ × ℕ × ℕ | 0 < a ∧ 0 < b ∧ 0 < c ∧
        ({a,b,c} : Set ℕ).Pairwise Nat.Coprime ∧ a+b=c ∧
        (ABC.radical <| a*b*c : ℝ)^(1+ε) < c}.Finite) :
    (fun N : ℕ => (RudinsConjecture.Qmax N:ℝ)) =O[atTop] fun N : ℕ => Real.sqrt N := by
  change (ABCExceptions ε).Finite at h
  exact rudin_of_abcAtReal he hlt (abcAtReal_of_finite he h)

end RudinABC

#print axioms RudinABC.formalConjectures_fixed_exponent_abc_implies_rudin
#print axioms RudinABC.uniformIntegerRudin_of_abcAtReal
#print axioms RudinABC.rudin_of_abcAtReal
