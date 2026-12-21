import StrongRudin.FixedPivotOddHandoff
import StrongRudin.FixedPivotFinitePrime

namespace StrongRudin.FixedPivot.OddHandoff
open StrongRudin.Archimedean WithZero

def Near {F : Type*} [Field F] (V : Valuation F ℤᵐ⁰) (a b : F) : Prop :=
  V (a-b) < 1

theorem near_symm {F : Type*} [Field F] (V : Valuation F ℤᵐ⁰) {a b : F}
    (h : Near V a b) : Near V b a := by
  unfold Near at *
  rwa [show b-a = -(a-b) by ring, V.map_neg]

theorem near_trans {F : Type*} [Field F] (V : Valuation F ℤᵐ⁰) {a b c : F}
    (h : Near V a b) (k : Near V b c) : Near V a c := by
  unfold Near at *
  rw [show a-c = (a-b)+(b-c) by ring]
  exact (V.map_add _ _).trans_lt (max_lt h k)

theorem near_neg {F : Type*} [Field F] (V : Valuation F ℤᵐ⁰) {a b : F}
    (h : Near V a b) : Near V (-a) (-b) := by
  unfold Near at *
  rwa [show -a-(-b) = -(a-b) by ring, V.map_neg]

theorem near_iff_positive {F : Type*} [Field F] (V : Valuation F ℤᵐ⁰) {a b : F}
    (h : a-b ≠ 0) : Near V a b ↔ 0 < rawExponent V (a-b) := by
  unfold Near rawExponent
  rw [lt_neg,neg_zero,← log_one]
  exact (log_lt_log (V.ne_zero_iff.mpr h) (by simp)).symm

private theorem anchor_notNear {F : Type*} [Field F] (V : Valuation F ℤᵐ⁰) {c : F}
    (h2 : V (2:F) = 1) (hc : V c = 1) : ¬ Near V c (-c) := by
  unfold Near
  rw [show c-(-c) = 2*c by ring, map_mul, h2,hc,mul_one]
  exact lt_irrefl 1

/-- One coherent relative-sign gauge exists for all pairs of four
normalized units. Unlike pairwise sign choices, this uses one common
residue anchor, so the three pairing widths use the same bits. -/
theorem relative_near_iff {F : Type*} [Field F] (V : Valuation F ℤᵐ⁰)
    {x y c : F} (h2 : V (2:F) = 1) (hc : V c = 1)
    (hx : Near V x c ∨ Near V x (-c)) (hy : Near V y c ∨ Near V y (-c)) :
    Near V x y ↔ (Near V x c ↔ Near V y c) := by
  have hn := anchor_notNear V h2 hc
  have excl (t : F) (ha : Near V t c) (hb : Near V t (-c)) : False :=
    hn (near_trans V (near_symm V ha) hb)
  constructor
  · intro h
    exact ⟨fun hx => near_trans V (near_symm V h) hx,fun hy => near_trans V h hy⟩
  · intro h
    rcases hx with hx | hx
    · exact near_trans V hx (near_symm V (h.mp hx))
    · rcases hy with hy | hy
      · exact (excl x (h.mpr hy) hx).elim
      · exact near_trans V hx (near_symm V hy)

def signedUnit {F : Type*} [Field F] (y : F) (s : Bool) : F :=
  if s then y else -y

noncomputable def gaugeEquiv {F : Type*} [Field F]
    (V : Valuation F ℤᵐ⁰) (y : Fin 4 → F) (c : F) : Signs ≃ Signs := by
  classical
  let f : Signs → Signs := fun s i => if Near V (y i) c then s i else !(s i)
  exact ⟨f,f,fun s => by funext i; by_cases h : Near V (y i) c <;> simp [f,h],
    fun s => by funext i; by_cases h : Near V (y i) c <;> simp [f,h]⟩

theorem signed_anchor_bit {F : Type*} [Field F] (V : Valuation F ℤᵐ⁰)
    (y : Fin 4 → F) (c : F) (h2 : V (2:F)=1) (hc : V c=1)
    (h : ∀ i, Near V (y i) c ∨ Near V (y i) (-c)) (s : Signs) (i : Fin 4) :
    Near V (signedUnit (y i) (s i)) c ↔ (gaugeEquiv V y c s i = true) := by
  classical
  have hn := anchor_notNear V h2 hc
  have ex (x : F) (ha : Near V x c) (hb : Near V x (-c)) : False :=
    hn (near_trans V (near_symm V ha) hb)
  change Near V (signedUnit (y i) (s i)) c ↔
    (if Near V (y i) c then s i else !(s i)) = true
  rcases h i with ha | hb
  · cases hs : s i
    · simp [signedUnit,ha]
      intro h'
      have hh := near_neg V h'
      rw [neg_neg] at hh
      exact ex _ ha hh
    · simp [signedUnit,ha]
  · have hn' : ¬Near V (y i) c := fun ha => ex _ ha hb
    cases hs : s i
    · have hh := near_neg V hb
      rw [neg_neg] at hh
      simp [signedUnit,hn',hh]
    · simp [signedUnit,hn']

theorem signed_pair_gauged {F : Type*} [Field F] (V : Valuation F ℤᵐ⁰)
    (y : Fin 4 → F) (c : F) (h2 : V (2:F)=1) (hc : V c=1)
    (h : ∀ i, Near V (y i) c ∨ Near V (y i) (-c)) (s : Signs) (i j : Fin 4) :
    Near V (signedUnit (y i) (s i)) (signedUnit (y j) (s j)) ↔
      gaugeEquiv V y c s i = gaugeEquiv V y c s j := by
  have hh (i : Fin 4) : Near V (signedUnit (y i) (s i)) c ∨
      Near V (signedUnit (y i) (s i)) (-c) := by
    cases hs : s i
    · rcases h i with ha | hb
      · exact Or.inr (by simpa [signedUnit,hs] using near_neg V ha)
      · exact Or.inl (by simpa [signedUnit,hs] using near_neg V hb)
    · simpa [signedUnit,hs] using h i
  rw [relative_near_iff V h2 hc (hh i) (hh j),signed_anchor_bit V y c h2 hc h,
    signed_anchor_bit V y c h2 hc h]
  cases gaugeEquiv V y c s i <;> cases gaugeEquiv V y c s j <;> simp

def signsTuple : Signs ≃ OriginalSigns where
  toFun s := (s 0,s 1,s 2,s 3)
  invFun b := ![b.1,b.2.1,b.2.2.1,b.2.2.2]
  left_inv s := by
    funext i
    have all : ∀ k : Fin 4, k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by decide +kernel
    have h := all i
    rcases h with rfl|rfl|rfl|rfl <;> rfl
  right_inv b := by rfl

/-- The concrete residue reindexing uses exactly the relative triples
consumed by OddPlaceTable.width_orders. -/
noncomputable def residueGauge {F : Type*} [Field F]
    (V : Valuation F ℤᵐ⁰) (y : Fin 4 → F) (c : F) : Signs ≃ OriginalSigns :=
  ((gaugeEquiv V y c).trans signsTuple).trans relativeSignsEquiv

private def frame (t : RelativeTriple) : Fin 4 → Bool :=
  ![false,t.1,t.2.1,t.2.2]

private theorem frame_residue {F : Type*} [Field F]
    (V : Valuation F ℤᵐ⁰) (y : Fin 4 → F) (c : F) (s : Signs) (i : Fin 4) :
    frame ((residueGauge V y c s).2) i =
      Bool.xor (gaugeEquiv V y c s 0) (gaugeEquiv V y c s i) := by
  have all : ∀ k : Fin 4, k=0 ∨ k=1 ∨ k=2 ∨ k=3 := by decide +kernel
  rcases all i with rfl|rfl|rfl|rfl
  · cases gaugeEquiv V y c s 0 <;> rfl
  · rfl
  · rfl
  · rfl

theorem residueFrame_eq {F : Type*} [Field F]
    (V : Valuation F ℤᵐ⁰) (y : Fin 4 → F) (c : F) (s : Signs) (i j : Fin 4) :
    frame ((residueGauge V y c s).2) i = frame ((residueGauge V y c s).2) j ↔
      gaugeEquiv V y c s i = gaugeEquiv V y c s j := by
  rw [frame_residue,frame_residue]
  generalize gaugeEquiv V y c s 0 = r
  generalize gaugeEquiv V y c s i = a
  generalize gaugeEquiv V y c s j = b
  cases r <;> cases a <;> cases b <;> decide

/-- Given actual pair exponents in the common residue frame, the range
of the three paired products is exactly the OddPlaceTable width model. -/
theorem width_orders_of_pair_orders {F : Type*} [Field F]
    (V : Valuation F ℤᵐ⁰) (y : Fin 4 → F) (c : F) (s : Signs)
    (n : Fin 5 → ℕ) (b p : ℕ) (σ : Pivot) (M : Fin 4 → Fin 4 → ℝ)
    (hm : ∀ i j, M i j = oddPairOrder (b.factorization p:ℝ)
      (slotVal n p σ i) (slotVal n p σ j) (gapVal n p σ i j)
      (gaugeEquiv V y c s i) (gaugeEquiv V y c s j)) :
    max (M 0 1+M 2 3) (max (M 0 2+M 1 3) (M 0 3+M 1 2)) -
      min (M 0 1+M 2 3) (min (M 0 2+M 1 3) (M 0 3+M 1 2)) =
      modelWidth n b p σ ((residueGauge V y c s).2) := by
  have he (i j) : M i j = oddPairOrder (b.factorization p:ℝ)
      (slotVal n p σ i) (slotVal n p σ j) (gapVal n p σ i j)
      (frame ((residueGauge V y c s).2) i) (frame ((residueGauge V y c s).2) j) := by
    simp only [hm,oddPairOrder,residueFrame_eq]
  rw [he 0 1,he 2 3,he 0 2,he 1 3,he 0 3,he 1 2]
  rfl

/-- Exact raw pair order at a finite-place valuation, in the same
coherent sign frame delivered to the three pairing widths. -/
theorem gauged_pair_order {F : Type*} [Field F]
    (V : Valuation F ℤᵐ⁰) (y : Fin 4 → F) (c : F) (s : Signs) (i j : Fin 4)
    (h2 : V (2:F)=1) (hc : V c=1)
    (h : ∀ k, Near V (y k) c ∨ Near V (y k) (-c))
    {zi zj : F} (hzi : zi ≠ 0) (hzj : zj ≠ 0)
    {e u ai aj g : ℤ} (he : 0 < e)
    (hvi : 2*rawExponent V zi=e*ai) (hvj : 2*rawExponent V zj=e*aj)
    (hdata : ∀ k, y k ≠ 0 ∧ rawExponent V (y k)=0)
    (hd : signedUnit (y i) (s i)-signedUnit (y j) (s j) ≠ 0)
    (hs : signedUnit (y i) (s i)+signedUnit (y j) (s j) ≠ 0)
    (hx : rawExponent V ((signedUnit (y i) (s i))^2-(signedUnit (y j) (s j))^2)
      = e*(2*u+g-ai-aj)) (hbud : 0 < 2*u+g-ai-aj) :
    (rawExponent V ((zi*zj)*(signedUnit (y i) (s i)-signedUnit (y j) (s j))):ℝ)/(e:ℝ)
      = oddPairOrder (u:ℝ) ai aj g (gaugeEquiv V y c s i) (gaugeEquiv V y c s j) := by
  let x := signedUnit (y i) (s i)
  let z := signedUnit (y j) (s j)
  have hunit (k : Fin 4) : signedUnit (y k) (s k) ≠ 0 ∧
      rawExponent V (signedUnit (y k) (s k)) = 0 := by
    unfold signedUnit
    split <;> simp [rawExponent_neg,(hdata k).1,(hdata k).2]
  have h2nz : (2:F) ≠ 0 := V.ne_zero_iff.mp (by simp [h2])
  have hval2 : rawExponent V (2:F) = 0 := by simp [rawExponent,h2]
  have hex := signed_pair_exact (rawExponent V) (rawExponent_mul V)
    (rawExponent_add V) (rawExponent_neg V)
    h2nz hval2 (hunit i).1 (hunit j).1 (hunit i).2 (hunit j).2
    hd hs hx (mul_pos he hbud)
  have hsg : 0 < rawExponent V (x-z) ↔
      gaugeEquiv V y c s i = gaugeEquiv V y c s j :=
    (near_iff_positive V hd).symm.trans (signed_pair_gauged V y c h2 hc h s i j)
  have hm : rawExponent V ((zi*zj)*(x-z)) =
      rawExponent V zi+rawExponent V zj+rawExponent V (x-z) := by
    rw [rawExponent_mul V (mul_ne_zero hzi hzj) hd, rawExponent_mul V hzi hzj]
  have heR : (e:ℝ) ≠ 0 := by exact_mod_cast he.ne'
  have hviR : 2*(rawExponent V zi:ℝ)=(e:ℝ)*(ai:ℝ) := by exact_mod_cast hvi
  have hvjR : 2*(rawExponent V zj:ℝ)=(e:ℝ)*(aj:ℝ) := by exact_mod_cast hvj
  change (rawExponent V ((zi*zj)*(x-z)):ℝ)/(e:ℝ) = _
  rw [hm,Int.cast_add,Int.cast_add,oddPairOrder]
  split
  · rename_i heq
    have hdpos := hsg.mpr heq
    have hdv : rawExponent V (x-z) = e*(2*u+g-ai-aj) := by
      rcases hex with ⟨_,hh,_⟩ | ⟨_,_,hh⟩
      · exact hh
      · exact (hdpos.ne' hh).elim
    have hh : (rawExponent V (x-z):ℝ) = (e:ℝ)*(2*(u:ℝ)+g-ai-aj) := by
      exact_mod_cast hdv
    apply (div_eq_iff heR).mpr
    nlinarith only [hviR,hvjR,hh]
  · rename_i hne
    have hdnp : ¬ 0 < rawExponent V (x-z) := hsg.not.mpr hne
    have hdv : rawExponent V (x-z) = 0 := by
      rcases hex with ⟨hh,_,_⟩ | ⟨_,_,hh⟩
      · exact (hdnp hh).elim
      · exact hh
    rw [hdv,Int.cast_zero,add_zero]
    apply (div_eq_iff heR).mpr
    nlinarith only [hviR,hvjR]

#print axioms gauged_pair_order
#print axioms width_orders_of_pair_orders
#print axioms residueGauge
#print axioms signed_pair_gauged
#print axioms relative_near_iff
end StrongRudin.FixedPivot.OddHandoff

