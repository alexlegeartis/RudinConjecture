import StrongRudin.Archimedean

/-!
# The contribution at infinity

A choice of reference roots in a common field gives the same finite
mean at every complex embedding. We first remove both fourth-root
choices by homogeneity, then reindex the sixteen signs to absorb the
square-root choices. All averages retain multiplicities.
-/

namespace StrongRudin.Archimedean
open Real Finset
noncomputable section

/-- A function of the two coordinates unchanged by a common phase. -/
def PhaseInvariant (f : ℂ → ℂ → ℝ) : Prop :=
  ∀ (c a b : ℂ), ‖c‖ = 1 → f (c*a) (c*b) = f a b

def logNorm (a b : ℂ) : ℝ := log (tripNorm a b)

theorem logNorm_phase : PhaseInvariant logNorm := by
  intro c a b hc
  have h : Complex.normSq c = 1 := by rw [Complex.normSq_eq_norm_sq,hc,one_pow]
  simp only [logNorm,tripNorm,normSquared,← mul_sub,Complex.normSq_mul,h,one_mul]

theorem fourMean_eq_of_pow {s t : ℂ} (h : t^4 = s^4) (f : ℂ → ℝ) :
    fourMean f t = fourMean f s := by
  rcases fourth_root_options h with rfl|rfl|rfl|rfl
  · rfl
  all_goals
    simp only [fourMean,mul_neg,neg_neg,← mul_assoc,Complex.I_mul_I,neg_one_mul]
    ring

/-- The first root is fixed and we average over the four relative phases. -/
def rotate (f : ℂ → ℂ → ℝ) (r s : ℂ) : ℝ :=
  fourMean (fun t => f (lifted r t).1 (lifted r t).2) s

theorem rotate_phase {f : ℂ → ℂ → ℝ} (hf : PhaseInvariant f) :
    PhaseInvariant (rotate f) := by
  intro c r s hc
  have step (t : ℂ) :
      f (lifted (c*r) (c*t)).1 (lifted (c*r) (c*t)).2 =
        f (lifted r t).1 (lifted r t).2 := by
    rw [show lifted (c*r) (c*t) = (c^2*(lifted r t).1,c^2*(lifted r t).2) by
      simp only [lifted,Prod.mk.injEq]; constructor <;> ring]
    exact hf (c^2) _ _ (by rw [norm_pow,hc,one_pow])
  simp only [rotate,fourMean,show -(c*s) = c*(-s) by ring,
    show Complex.I*(c*s) = c*(Complex.I*s) by ring,
    show -(c*(Complex.I*s)) = c*(-(Complex.I*s)) by ring,step]

private theorem rotate_base {f : ℂ → ℂ → ℝ} (hf : PhaseInvariant f)
    {r s r' s' : ℂ} (hr : r'^4 = r^4) (hs : s'^4 = s^4) :
    rotate f r' s' = rotate f r s := by
  have haux (c : ℂ) (hc : c^4 = 1) (e : r' = c*r) :
      rotate f r' s' = rotate f r s := by
    have one : ‖c‖ = 1 := by
      apply (pow_left_inj₀ (norm_nonneg c) zero_le_one (show (4:ℕ) ≠ 0 by decide)).mp
      rw [← norm_pow,hc,norm_one,one_pow]
    rw [e,← rotate_phase hf c r s one]
    exact fourMean_eq_of_pow (hs.trans (by rw [mul_pow,hc,one_mul])) _
  have i4 : Complex.I^4 = 1 := by
    rw [show (4:ℕ) = 2*2 by decide,pow_mul,Complex.I_sq]; norm_num
  rcases fourth_root_options hr with h|h|h|h
  · exact haux 1 (one_pow _) (by simpa using h)
  · exact haux (-1) (by norm_num) (by simpa using h)
  · exact haux Complex.I i4 h
  · exact haux (-Complex.I) (by rw [show (-Complex.I)^4 = Complex.I^4 by ring,i4]) (by simpa using h)

def liftMean (f : ℂ → ℂ → ℝ) (a b : ℂ) : ℝ :=
  rotate f (referenceRoot 4 a) (referenceRoot 4 b)

theorem liftMean_eq {f : ℂ → ℂ → ℝ} (hf : PhaseInvariant f)
    {a b r s : ℂ} (ra : r^4 = a) (sb : s^4 = b) :
    rotate f r s = liftMean f a b :=
  rotate_base hf (ra.trans (referenceRoot_pow (by decide) a).symm)
    (sb.trans (referenceRoot_pow (by decide) b).symm)

theorem liftMean_phase {f : ℂ → ℂ → ℝ} (hf : PhaseInvariant f) :
    PhaseInvariant (liftMean f) := by
  intro c a b hc
  let d := referenceRoot 4 c
  have hd : d^4 = c := referenceRoot_pow (by decide) c
  have h1 : ‖d‖ = 1 := by
    apply (pow_left_inj₀ (norm_nonneg d) zero_le_one (show (4:ℕ) ≠ 0 by decide)).mp
    rw [← norm_pow,hd,hc,one_pow]
  have t (z : ℂ) : (d * referenceRoot 4 z)^4 = c*z := by
    rw [mul_pow,hd,referenceRoot_pow (by decide)]
  rw [← liftMean_eq hf (t a) (t b),rotate_phase hf d _ _ h1]
  rfl

def twoLifts : ℂ → ℂ → ℝ := liftMean (liftMean logNorm)

theorem twoLifts_phase : PhaseInvariant twoLifts :=
  liftMean_phase (liftMean_phase logNorm_phase)

abbrev Label := Equiv.Perm (Fin 5)
abbrev Signs := Fin 4 → Bool

def signedMean (x : Fin 5 → ℝ) (z : Label → Fin 4 → ℂ) : ℝ :=
  fmean fun u : InitialChoice => twoLifts (firstCoords x z u).1 (firstCoords x z u).2

private def phase (b : Bool) : ℂ := if b then -1 else 1

private def twist (d e : Signs) : Signs :=
  fun i => if d i then !(e i) else e i

private theorem twist_twice (d e : Signs) : twist d (twist d e) = e := by
  funext i
  cases h : d i <;> simp [twist,h]

private theorem twist_minor (x : Fin 4 → ℝ) (z : Fin 4 → ℂ) (d e : Signs) (i j : Fin 4) :
    signedMinor x (fun k => phase (d k)*z k) e i j =
      phase (d i)*phase (d j)*signedMinor x z (twist d e) i j := by
  cases hi : d i <;> cases hj : d j <;> cases ei : e i <;> cases ej : e j <;>
    simp [signedMinor,twist,phase,hi,hj,ei,ej] <;> ring

private theorem twist_pair (x : Fin 4 → ℝ) (z : Fin 4 → ℂ) (d e : Signs) :
    let p := initialPair x (fun k => phase (d k)*z k) e
    let q := initialPair x z (twist d e)
    twoLifts p.1 p.2 = twoLifts q.1 q.2 := by
  let c := phase (d 0)*phase (d 1)*phase (d 2)*phase (d 3)
  have unit (b : Bool) : ‖phase b‖ = 1 := by cases b <;> simp [phase]
  have hc : ‖c‖ = 1 := by simp [c,unit]
  dsimp only
  rw [← twoLifts_phase c (initialPair x z (twist d e)).1 (initialPair x z (twist d e)).2 hc]
  simp only [initialPair,twist_minor,c]
  congr 1 <;> ring

/-- Rechoosing the four square roots for any labeling reindexes the signs.
Both initial coordinates acquire the same factor of absolute value one. -/
theorem signedMean_eq_on {ι : Type*} [Fintype ι] (label : ι → Label) (x : Fin 5 → ℝ) {z w : Label → Fin 4 → ℂ}
    (h : ∀ σ i, (z σ i)^2 = (w σ i)^2) :
    (fmean fun u : ι × Signs =>
      let p := firstCoords x z (label u.1,u.2)
      twoLifts p.1 p.2) =
    (fmean fun u : ι × Signs =>
      let p := firstCoords x w (label u.1,u.2)
      twoLifts p.1 p.2) := by
  have ex (σ : Label) (i : Fin 4) : ∃ b : Bool, z σ i = phase b*w σ i := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h σ i) with u|u
    · exact ⟨false,by simp [phase,u]⟩
    · exact ⟨true,by simp [phase,u]⟩
  choose d hd using ex
  let flip : ι × Signs → ι × Signs := fun u => (u.1,twist (d (label u.1)) u.2)
  have inv : Function.Involutive flip := by
    rintro ⟨σ,e⟩
    simp only [flip,twist_twice]
  unfold fmean
  apply congrArg (fun a : ℝ => a / (Fintype.card (ι × Signs):ℝ))
  apply Fintype.sum_equiv (Function.Involutive.toPerm flip inv)
  rintro ⟨σ,e⟩
  have zσ : z (label σ) = fun k => phase (d (label σ) k)*w (label σ) k := funext (hd (label σ))
  simp only [flip,firstCoords,zσ]
  exact twist_pair _ _ _ _

theorem signedMean_eq (x : Fin 5 → ℝ) {z w : Label → Fin 4 → ℂ}
    (h : ∀ σ i, (z σ i)^2 = (w σ i)^2) :
    signedMean x z = signedMean x w :=
  signedMean_eq_on id x h

/-- Evaluate the common value with the reference roots used for the
finite complex estimate. -/
theorem signedMean_canonical (n x : Fin 5 → ℝ) (z : Label → Fin 4 → ℂ)
    (hz : ∀ σ i, (z σ i)^2 = ((n (σ 4) - n (σ (labelSlot i)):ℝ):ℂ)) :
    signedMean x z = canonicalFinalMean n x := by
  let w (σ : Label) (i : Fin 4) := referenceRoot 2 ((n (σ 4) - n (σ (labelSlot i)):ℝ):ℂ)
  have hw (σ : Label) (i : Fin 4) : (z σ i)^2 = (w σ i)^2 :=
    (hz σ i).trans (referenceRoot_pow (by decide) _).symm
  rw [signedMean_eq x hw]
  rfl

variable {F : Type*} [Field F]

/-- The four phases in the common field. The choice of square root of
minus one is allowed to change under an embedding. -/
def phases (j : F) (g : F → ℝ) (s : F) : ℝ :=
  (g s + g (-s) + g (j*s) + g (-(j*s)))/4

private theorem phases_map (φ : F →+* ℂ) {j : F} (hj : j^2 = -1) (s : F)
    {g : F → ℝ} {f : ℂ → ℝ} (h : ∀ t, t^4 = s^4 → g t = f (φ t)) :
    phases j g s = fourMean f (φ s) := by
  have hI : (φ j)^2 = Complex.I^2 := by rw [← map_pow,hj,map_neg,map_one,Complex.I_sq]
  have hp : (j*s)^4 = s^4 := by
    rw [mul_pow,show j^4 = 1 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,hj]; norm_num,one_mul]
  have hn (z : F) : (-z)^4 = z^4 := by ring
  rw [phases,fourMean,h s rfl,h _ (hn s),h _ hp,h _ ((hn _).trans hp),
    map_neg,map_neg,map_mul]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hI with e|e
  · rw [e]
  · rw [e,neg_mul,neg_neg]; ring

def stepPair (r s : F) : F × F := (2*(r^2+s^2),(r+s)^2)

private theorem step_mean_map (φ : F →+* ℂ) {j : F} (hj : j^2 = -1)
    {f : ℂ → ℂ → ℝ} (hf : PhaseInvariant f) {a b r s : F}
    (hr : r^4 = a) (hs : s^4 = b)
    {g : F → ℝ} (h : ∀ t, t^4 = b → g t =
      f (φ (stepPair r t).1) (φ (stepPair r t).2)) :
    phases j g s = liftMean f (φ a) (φ b) := by
  rw [← liftMean_eq hf (r := φ r) (s := φ s)
      (by rw [← map_pow,hr]) (by rw [← map_pow,hs])]
  apply phases_map φ hj
  intro t ht
  rw [h t (ht.trans hs)]
  simp only [stepPair,lifted,map_mul,map_add,map_ofNat,map_pow]

def fieldPair (x : Fin 5 → ℤ) (z : Label → Fin 4 → F) (u : InitialChoice) : F × F :=
  let y (i : Fin 4) : F := if u.2 i then (x (u.1 (labelSlot i)):F) else -(x (u.1 (labelSlot i)):F)
  let m (i k : Fin 4) := y i*z u.1 k - y k*z u.1 i
  (m 0 1*m 2 3,m 0 2*m 1 3)

/-- Reference roots in a single field for the two successive lifts.
Only the four branches above each initial choice constrain the second lift. -/
structure Lifts (F : Type*) [Field F] (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) where
  j : F
  j_sq : j^2 = -1
  z : Label → Fin 4 → F
  z_sq : ∀ σ i, (z σ i)^2 = (n (σ 4):F) - n (σ (labelSlot i))
  r : InitialChoice → F
  s : InitialChoice → F
  r_pow : ∀ u, (r u)^4 = (fieldPair x z u).1
  s_pow : ∀ u, (s u)^4 = (fieldPair x z u).2
  r' : InitialChoice → F → F
  s' : InitialChoice → F → F
  r'_pow : ∀ u t, t^4 = (fieldPair x z u).2 → (r' u t)^4 = (stepPair (r u) t).1
  s'_pow : ∀ u t, t^4 = (fieldPair x z u).2 → (s' u t)^4 = (stepPair (r u) t).2

namespace Lifts
variable {n : Fin 5 → ℕ} {x : Fin 5 → ℤ} (D : Lifts F n x)

/-- Reference data always exist over the complex numbers. A common
number field for the spectral specialization can use any choices with
the indicated powers. -/
def complex (n : Fin 5 → ℕ) (x : Fin 5 → ℤ) : Lifts ℂ n x :=
  let z (σ : Label) (i : Fin 4) := referenceRoot 2 ((n (σ 4):ℂ) - n (σ (labelSlot i)))
  let r (u : InitialChoice) := referenceRoot 4 (fieldPair x z u).1
  { j := Complex.I
    j_sq := Complex.I_sq
    z := z
    z_sq := fun _ _ => referenceRoot_pow (by decide) _
    r := r
    s := fun u => referenceRoot 4 (fieldPair x z u).2
    r_pow := fun _ => referenceRoot_pow (by decide) _
    s_pow := fun _ => referenceRoot_pow (by decide) _
    r' := fun u t => referenceRoot 4 (stepPair (r u) t).1
    s' := fun u t => referenceRoot 4 (stepPair (r u) t).2
    r'_pow := fun _ _ _ => referenceRoot_pow (by decide) _
    s'_pow := fun _ _ _ => referenceRoot_pow (by decide) _ }

def meanOn {ι : Type*} [Fintype ι] (label : ι → Label) (φ : F →+* ℂ) : ℝ :=
  fmean fun v : ι × Signs =>
    let u : InitialChoice := (label v.1,v.2)
    phases D.j (fun t => phases D.j (fun v =>
      let p := stepPair (D.r' u t) v
      logNorm (φ p.1) (φ p.2)) (D.s' u t)) (D.s u)

/-- All field operations are performed before applying the embedding.
The resulting mean is independent of both the embedding and the roots. -/
theorem meanOn_eq {ι : Type*} [Fintype ι] (label : ι → Label) (φ : F →+* ℂ) :
    D.meanOn label φ = fmean (fun v : ι × Signs =>
      let z (σ : Label) (i : Fin 4) :=
        referenceRoot 2 (((n (σ 4):ℝ) - n (σ (labelSlot i)):ℝ):ℂ)
      let p := firstCoords (fun i => x i) z (label v.1,v.2)
      twoLifts p.1 p.2) := by
  let z (σ : Label) (i : Fin 4) := φ (D.z σ i)
  have hz (σ : Label) (i : Fin 4) :
      (z σ i)^2 = (((n (σ 4):ℝ) - n (σ (labelSlot i)):ℝ):ℂ) := by
    simp only [z,← map_pow,D.z_sq,map_sub,map_natCast,Complex.ofReal_sub,Complex.ofReal_natCast]
  let w (σ : Label) (i : Fin 4) :=
    referenceRoot 2 (((n (σ 4):ℝ) - n (σ (labelSlot i)):ℝ):ℂ)
  have hw (σ : Label) (i : Fin 4) : (z σ i)^2 = (w σ i)^2 :=
    (hz σ i).trans (referenceRoot_pow (by decide) _).symm
  refine Eq.trans ?_ (signedMean_eq_on label (fun i => (x i:ℝ)) hw)
  unfold meanOn
  apply congrArg fmean
  funext v
  let u : InitialChoice := (label v.1,v.2)
  dsimp only
  have eq : (φ (fieldPair x D.z u).1,φ (fieldPair x D.z u).2) =
      firstCoords (fun i => x i) z u := by
    simp only [firstCoords,fieldPair,initialPair,signedMinor,z,map_mul,map_sub,
      apply_ite φ,map_neg,map_intCast,Complex.ofReal_intCast]
  rw [← eq]
  apply step_mean_map φ D.j_sq (liftMean_phase logNorm_phase) (D.r_pow u) (D.s_pow u)
  intro t ht
  exact step_mean_map φ D.j_sq logNorm_phase (D.r'_pow u t ht) (D.s'_pow u t ht)
    (fun _ _ => rfl)

def atEmbedding (φ : F →+* ℂ) : ℝ := D.meanOn id φ

theorem atEmbedding_eq (φ : F →+* ℂ) :
    D.atEmbedding φ = canonicalFinalMean (fun i => n i) (fun i => x i) :=
  D.meanOn_eq id φ

/-- Use one embedding per infinite place with its local degree, or list
all embeddings with multiplicity one. -/
def weightedMean {ι : Type*} [Fintype ι] (φ : ι → F →+* ℂ) (d : ι → ℕ) : ℝ :=
  (∑ v, (d v:ℝ)*D.atEmbedding (φ v)) / (∑ v, (d v:ℝ))

theorem weightedMean_eq {ι : Type*} [Fintype ι] (φ : ι → F →+* ℂ) (d : ι → ℕ)
    (hd : 0 < ∑ v, d v) :
    D.weightedMean φ d = canonicalFinalMean (fun i => n i) (fun i => x i) := by
  have hp : (0:ℝ) < ∑ v, (d v:ℝ) := by exact_mod_cast hd
  simp only [weightedMean,atEmbedding_eq,← sum_mul]
  exact (div_eq_iff hp.ne').mpr (mul_comm _ _)

end Lifts
end
end StrongRudin.Archimedean

namespace StrongRudin
open Real RudinABC StrongRudin.Archimedean

variable {q a : ℤ} {n : Fin 5 → ℕ}

/-- Only the spectral, odd and dyadic inequalities use the common
values B and G. The archimedean term will be fixed by the window. -/
def LocalBounds (q a : ℤ) (n : Fin 5 → ℕ) (A B G : ℝ) : Prop :=
  let X := fiveLogRootAverage q a n
  let V := log (windowProductNat n)
  let O := log (oddComplement (windowProductNat n))
  G + B + X + O/20 ≤ 2*A - 0.7 ∧
    0.021*(X-V/5) - (17/40)*O ≤ G ∧
    -(17/4)*log 2 ≤ B

/-- The mean at infinity is determined by q, a and the hit positions. -/
def ThreeLocalEstimates : Prop :=
  ∀ {N K : ℕ} {q a : ℤ}, Short N K q a → 8 ∣ q →
    ∀ n : Fin 5 → ℕ, StrictMono n → 1 ≤ n 0 →
      (∀ i, n i ∈ squareIndices N q a) →
        ∃ B G, LocalBounds q a n (fiveWindowArchimedeanMean q a n) B G

/-- The field-valued weighted term for an actual five-hit window. -/
theorem Archimedean.Lifts.weightedMean_eq_window {F : Type*} [Field F]
    {ι : Type*} [Fintype ι] {x : Fin 5 → ℤ} (D : Lifts F n x)
    (φ : ι → F →+* ℂ) (d : ι → ℕ) (hd : 0 < ∑ v, d v)
    (hx : ∀ i, 0 ≤ x i) (hit : ∀ i, (x i)^2 = a + q*n i) :
    D.weightedMean φ d = fiveWindowArchimedeanMean q a n := by
  have h : (fun i => sqrt ((a:ℝ)+q*(n i:ℝ))) = fun i => (x i:ℝ) := by
    funext i
    rw [show (a:ℝ)+q*(n i:ℝ) = (x i:ℝ)^2 by exact_mod_cast (hit i).symm]
    exact Real.sqrt_sq (by exact_mod_cast hx i)
  rw [D.weightedMean_eq φ d hd,fiveWindowArchimedeanMean,h]

/-- A proof using a common field can supply the three estimates with
its own weighted sum. No separate comparison of the means is needed. -/
theorem localBounds_of_places {F : Type*} [Field F]
    {ι : Type*} [Fintype ι] {x : Fin 5 → ℤ} (D : Lifts F n x)
    (φ : ι → F →+* ℂ) (d : ι → ℕ) (hd : 0 < ∑ v, d v)
    (hx : ∀ i, 0 ≤ x i) (hit : ∀ i, (x i)^2 = a + q*n i)
    {B G : ℝ} (h : LocalBounds q a n (D.weightedMean φ d) B G) :
    LocalBounds q a n (fiveWindowArchimedeanMean q a n) B G := by
  rwa [D.weightedMean_eq_window φ d hd hx hit] at h

theorem actual_five_windows_of_three (h : ThreeLocalEstimates) :
    ActualFiveWindowEstimates := by
  intro N K q a short q8 n hn hpos hmem
  obtain ⟨B,G,spec,odd,dyadic⟩ := h short q8 n hn hpos hmem
  exact ⟨fiveWindowArchimedeanMean q a n,B,G,spec,odd,dyadic,
    short.five_window_archimedean n hn hpos⟩

theorem upper_of_three_local_estimates (h : ThreeLocalEstimates) : Upper :=
  upper_of_actual_five_windows (actual_five_windows_of_three h)

end StrongRudin
