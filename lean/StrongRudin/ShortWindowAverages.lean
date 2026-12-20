import StrongRudin.VandermondeAverage
import StrongRudin.Positions
import StrongRudin.Gap

namespace StrongRudin
open RudinABC

theorem Short.span_lt_y {N K : ℕ} {q a : ℤ} (h : Short N K q a) :
    ((N-1 : ℕ) : ℝ) < 3*(K:ℝ)^2/8 := by
  have hh : N-1 ≤ idx (K-1) := span_bound h.excess
  have hr : root (K-1) ≤ 3*K-1 := by
    have := h.many
    unfold root
    split <;> omega
  have hb := h.many
  have hk : (1 : ℝ) ≤ K := by exact_mod_cast (show 1 ≤ K by omega)
  have hrR : (root (K-1) : ℝ) ≤ 3*(K:ℝ)-1 := by
    have he : ((3*K-1 : ℕ):ℝ) = 3*(K:ℝ)-1 := by push_cast [Nat.cast_sub (by omega : 1 ≤ 3*K)]; ring
    rw [←he]
    exact_mod_cast hr
  have hs : (root (K-1) : ℝ)^2 ≤ (3*(K:ℝ)-1)^2 := by
    have h₀ : 0 ≤ (root (K-1) : ℝ) := by positivity
    nlinarith [mul_nonneg (sub_nonneg.mpr hrR) (show 0 ≤ 3*(K:ℝ)-1+(root (K-1):ℝ) by linarith)]
  have he : 24 * (idx (K-1) : ℝ) + 1 = (root (K-1) : ℝ)^2 := by
    exact_mod_cast root_identity (K-1)
  have hhR : ((N-1 : ℕ) : ℝ) ≤ (idx (K-1):ℝ) := by exact_mod_cast hh
  nlinarith

theorem doubled_logroot_ratio {a q nmin nmax Y : ℝ}
    (ha : 0 ≤ a) (hq : 0 < q) (hmin : 1 ≤ nmin)
    (hmax0 : 0 < nmax) (hmax : nmax ≤ Y) (hY : 1 ≤ Y) :
    2 * (Real.log (a+q*nmax)/2 - Real.log (a+q*nmin)/2) ≤ Real.log Y := by
  have hd : 0 < a+q*nmin := add_pos_of_nonneg_of_pos ha (mul_pos hq (by linarith))
  have hn : 0 < a+q*nmax := add_pos_of_nonneg_of_pos ha (mul_pos hq hmax0)
  have hy0 : 0 < Y := by linarith
  have hqY : 0 ≤ q*Y := mul_nonneg hq.le hy0.le
  have hmul : a+q*nmax ≤ (a+q*nmin)*Y := by
    nlinarith only [mul_le_mul_of_nonneg_left hmax hq.le,
      mul_nonneg ha (sub_nonneg.mpr hY), mul_nonneg (sub_nonneg.mpr hmin) hqY]
  have hfrac : (a+q*nmax)/(a+q*nmin) ≤ Y := (div_le_iff₀ hd).mpr (by simpa [mul_comm] using hmul)
  have hl := Real.log_le_log (div_pos hn hd) hfrac
  rw [Real.log_div hn.ne' hd.ne'] at hl
  linarith only [hl]

/-- The two endpoint inputs needed by the five-window averaging proof. -/
theorem Short.root_window_endpoints {N K : ℕ} {q a : ℤ} (h : Short N K q a)
    {x : ℕ → ℝ} (hx0 : 1 ≤ x 0) (hxe : 1 ≤ x (K-5+3))
    (hxlast : x (K-5+3) ≤ ((N-1 : ℕ) : ℝ)) :
    x (K-5+3) - x 0 ≤ ((K-5 : ℕ):ℝ) * (3*(K:ℝ)^2/(2*((K-5 : ℕ):ℝ)))/4 ∧
      2*(Real.log ((a:ℝ)+q*x (K-5+3))/2 - Real.log ((a:ℝ)+q*x 0)/2)
        ≤ Real.log (3*(K:ℝ)^2/8) := by
  have hs := h.span_lt_y
  have hm : (0 : ℝ) < ((K-5 : ℕ):ℝ) := by
    have := h.many
    exact_mod_cast (by omega : 0 < K-5)
  have he : ((K-5 : ℕ):ℝ) * (3*(K:ℝ)^2/(2*((K-5 : ℕ):ℝ)))/4 = 3*(K:ℝ)^2/8 := by
    field_simp [hm.ne'];
    ring
  refine ⟨by rw [he]; linarith only [hs,hx0,hxlast],?_⟩
  obtain ⟨r,hr⟩ := h.start
  have ha0 : 0 ≤ a := hr.symm ▸ mul_self_nonneg r
  have hY : (1:ℝ) ≤ 3*(K:ℝ)^2/8 := by
    have hk : (13:ℝ) ≤ K := by exact_mod_cast h.many
    nlinarith only [hk, sq_nonneg ((K:ℝ)-13)]
  exact doubled_logroot_ratio (by exact_mod_cast ha0) (by exact_mod_cast h.positive)
    hx0 (by linarith only [hxe]) (hxlast.trans hs.le) hY

#print axioms StrongRudin.Short.root_window_endpoints

theorem Short.window_positions {N K : ℕ} {q a : ℤ} (h : Short N K q a) :
    ∃ n : ℕ → ℕ, StrictMono n ∧ 1 ≤ n 0 ∧
      (∀ i ≤ K-5+3, n i ∈ squareIndices N q a) := by
  let s := squareIndices N q a
  have hc : s.card = K := h.count
  let e := s.orderEmbOfFin hc
  have hk := h.many
  let f (i : ℕ) := if hi : i+1 < K then e ⟨i+1,hi⟩ else N+i
  have hmem (i : ℕ) (hi : i+1 < K) : f i ∈ s := by
    simp only [f, dif_pos hi]
    exact s.orderEmbOfFin_mem hc _
  have hlt (i : ℕ) (hi : i+1 < K) : f i < N :=
    ((mem_squareIndices ..).mp (hmem i hi)).1
  refine ⟨f,?_,?_,fun i hi => hmem i (by omega)⟩
  · intro i j hij
    by_cases h₁ : i+1 < K <;> by_cases h₂ : j+1 < K
    · simp only [f,dif_pos h₁,dif_pos h₂]
      exact e.strictMono (by change i+1 < j+1; omega)
    · have ht := hlt i h₁
      rw [show f j = N+j by simp [f,h₂]]
      omega
    · omega
    · simp only [f,dif_neg h₁,dif_neg h₂]
      omega
  · simp only [f,dif_pos (show 0+1<K by omega)]
    have ht : e ⟨0,(by omega : 0<K)⟩ < e ⟨0+1,(by omega : 0+1<K)⟩ :=
      e.strictMono (by change (0:ℕ) < 1; decide)
    omega

#print axioms StrongRudin.Short.window_positions

noncomputable def progressionLogRoot (q a : ℤ) (x : ℝ) : ℝ :=
  Real.log ((a:ℝ)+(q:ℝ)*x)/2

theorem Short.upper_from_local_windows {N K : ℕ} {q a : ℤ} (h : Short N K q a)
    (hlocal : ∀ n : ℕ → ℕ, StrictMono n → 1 ≤ n 0 →
      (∀ i ≤ K-5+3, n i ∈ squareIndices N q a) →
      ∀ i < K-5,
      0.021 * (Real.log (q:ℝ)/2) ≤ 0.38 * Real.log (windowV (fun j => (n j:ℝ)) i).prod +
        0.5 * Real.log ((n (i+4):ℝ)-n i) +
        (progressionLogRoot q a (n (i+4)) -
          (progressionLogRoot q a (n i)+progressionLogRoot q a (n (i+1))+
           progressionLogRoot q a (n (i+2))+progressionLogRoot q a (n (i+3))+
           progressionLogRoot q a (n (i+4)))/5) + 4.88) :
    0.021*Real.log (q:ℝ)/2 ≤ windowRate K := by
  obtain ⟨n,hn,hn0,hmem⟩ := h.window_positions
  have hlast := (mem_squareIndices ..).mp (hmem (K-5+3) (by omega)) |>.1
  have hnlast : n (K-5+3) ≤ N-1 := by omega
  have hne : 1 ≤ n (K-5+3) := hn0.trans (hn.monotone (by omega))
  obtain ⟨hs,hr⟩ := h.root_window_endpoints (x:=fun j => (n j:ℝ))
    (by exact_mod_cast hn0) (by exact_mod_cast hne) (by exact_mod_cast hnlast)
  have hnR : StrictMono (fun j => (n j : ℝ)) := by
    intro i j hij
    change (n i : ℝ) < (n j : ℝ)
    exact_mod_cast hn hij
  let ell := fun j => progressionLogRoot q a (n j)
  have hq : (0:ℝ) < q := by exact_mod_cast h.positive
  obtain ⟨r,hr'⟩ := h.start
  have ha : 0 ≤ a := hr'.symm ▸ mul_self_nonneg r
  have haR : (0:ℝ) ≤ a := by exact_mod_cast ha
  have hell : Monotone ell := by
    intro i j hij
    have hin : (1:ℝ) ≤ n i := by exact_mod_cast hn0.trans (hn.monotone (by omega))
    have hpr : 0 < (a:ℝ)+(q:ℝ)*(n i:ℝ) :=
      add_pos_of_nonneg_of_pos haR (mul_pos hq (by linarith))
    have hl : (a:ℝ)+(q:ℝ)*(n i:ℝ) ≤ (a:ℝ)+(q:ℝ)*(n j:ℝ) :=
      add_le_add (le_refl (a : ℝ)) (mul_le_mul_of_nonneg_left (hnR.monotone hij) hq.le)
    have hh := Real.log_le_log hpr hl
    unfold ell progressionLogRoot
    linarith only [hh]
  have hm : 0 < K-5 := by have := h.many; omega
  have hmR : (0:ℝ) < ((K-5 : ℕ):ℝ) := by exact_mod_cast hm
  have hU : 0 < 3*(K:ℝ)^2/(2*((K-5 : ℕ):ℝ)) := by
    have hK : (0:ℝ) < K := by exact_mod_cast (show 0 < K by omega)
    positivity
  have hz := averaged_window_bound (fun j => (n j:ℝ)) hnR ell hell hm hU hs hr
    (hlocal n hn hn0 hmem)
  unfold windowRate
  rw [Nat.cast_sub (by have := h.many; omega : 5 ≤ K), Nat.cast_ofNat] at hz
  linarith only [hz]

#print axioms StrongRudin.Short.upper_from_local_windows
end StrongRudin
