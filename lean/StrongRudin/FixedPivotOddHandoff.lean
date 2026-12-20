import StrongRudin.FixedPivotSpectralPlaces
import StrongRudin.OddSplitExpectation
import StrongRudin.OddFixedPivotWidth
import StrongRudin.FixedPivotOddCharge
import StrongRudin.FixedPivotOddSummation

namespace StrongRudin.FixedPivot.OddHandoff
open Real Finset StrongRudin.Archimedean StrongRudin
noncomputable section

def oddPrimeImage {F P : Type*} [Fintype P] (Z : CommonPlaceList F P) : Finset ℕ :=
  (Finset.univ.image Z.p).erase 2

def slotVal (n : Fin 5 → ℕ) (p : ℕ) (σ : Pivot) (i : Fin 4) : ℝ :=
  ((OddSum.pivotDistance n (permSlot σ i)).factorization p:ℝ)

def gapVal (n : Fin 5 → ℕ) (p : ℕ) (σ : Pivot) (i j : Fin 4) : ℝ :=
  ((((n (σ.val (labelSlot i)):ℤ) - (n (σ.val (labelSlot j)):ℤ)).natAbs).factorization p:ℝ)

def modelWidth (n : Fin 5 → ℕ) (b p : ℕ) (σ : Pivot) (s : RelativeTriple) : ℝ :=
  let v := fun i j s t => oddPairOrder (b.factorization p:ℝ)
    (slotVal n p σ i) (slotVal n p σ j) (gapVal n p σ i j) s t
  let a := v 0 1 false s.1 + v 2 3 s.2.1 s.2.2
  let b := v 0 2 false s.2.1 + v 1 3 s.1 s.2.2
  let c := v 0 3 false s.2.2 + v 1 2 s.1 s.2.1
  max a (max b c) - min a (min b c)

private theorem sum_slotVal (n : Fin 5 → ℕ) (p : ℕ) (σ : Pivot) :
    (∑ i : Fin 4, slotVal n p σ i) = (OddSum.pivotVP n p:ℝ) := by
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective (permSlot σ)
    ⟨permSlot_injective σ,Finite.surjective_of_injective (permSlot_injective σ)⟩
  have s := e.sum_comp (fun i : Fin 4 => ((OddSum.pivotDistance n i).factorization p:ℝ))
  rw [OddSum.pivotVP,Nat.cast_sum]
  exact s

private theorem widthMean_bound {n : Fin 5 → ℕ} {b p : ℕ}
    (width : PivotChoice → ℝ) (residue : Pivot → (Signs ≃ OriginalSigns))
    (nonneg : ∀ u, 0 ≤ width u)
    (model : ∀ σ s, OddSum.pivotVP n p < 2*b.factorization p →
      width (σ,s) = modelWidth n b p σ ((residue σ s).2)) :
    (3/2:ℝ)*((b.factorization p:ℝ)-(OddSum.pivotVP n p:ℝ)/2) ≤ fmean width := by
  let u := (b.factorization p:ℝ)
  let r := (OddSum.pivotVP n p:ℝ)
  have rg : 0 ≤ r := by positivity
  by_cases active : OddSum.pivotVP n p < 2*b.factorization p
  · have one (σ : Pivot) : (3/2:ℝ)*(u-r/2) ≤ fmean (fun s : Signs => width (σ,s)) := by
      let f : OriginalSigns → ℝ := fun s => width (σ,(residue σ).symm s)
      have norm : fmean (fun s : Signs => width (σ,s)) = fmean f := by
        unfold fmean
        rw [show Fintype.card Signs = Fintype.card OriginalSigns from
          Fintype.card_congr (residue σ)]
        have se := (residue σ).sum_comp f
        simpa [f] using congrArg (fun z : ℝ => z/(Fintype.card OriginalSigns:ℝ)) se
      rw [norm, fmean_product]
      have fib (ref : Bool) : (3/2:ℝ)*(u-r/2) ≤
          fmean (fun s : RelativeTriple => f (ref,s)) := by
        change _ ≤ (∑ s : RelativeTriple, f (ref,s))/(Fintype.card RelativeTriple:ℝ)
        rw [oddSplitCard.2]
        apply oddSplitExpectation _ _ _ rg (fun s => nonneg _)
        intro triple split
        have hcase : (triple.1 = true ∧ triple.2.1 = true ∧ triple.2.2 = false) ∨
            (triple.1 = true ∧ triple.2.1 = false ∧ triple.2.2 = true) ∨
            (triple.1 = false ∧ triple.2.1 = true ∧ triple.2.2 = true) := by
          obtain ⟨i,j,k⟩ := triple
          cases i <;> cases j <;> cases k <;> simp [relSplit] at split ⊢
        have ob := oddFixedPivotSplitWidth u (slotVal n p σ) (gapVal n p σ)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
          triple.1 triple.2.1 triple.2.2 hcase
        have fe : f (ref,triple) = modelWidth n b p σ triple := by
          unfold f
          rw [model σ _ active,Equiv.apply_symm_apply]
        change 4*u-r ≤ f (ref,triple)
        rw [fe]
        have ar := sum_slotVal n p σ
        rw [Fin.sum_univ_four] at ar
        change slotVal n p σ 0+slotVal n p σ 1+slotVal n p σ 2+slotVal n p σ 3 = r at ar
        rw [← ar]
        exact ob
      change _ ≤ (∑ s : Bool, fmean (fun t : RelativeTriple => f (s,t)))/(Fintype.card Bool:ℝ)
      rw [Fintype.card_bool]
      have hh := Finset.sum_le_sum (s := (univ : Finset Bool)) (fun s _ => fib s)
      rw [Finset.sum_const,Finset.card_univ,Fintype.card_bool,nsmul_eq_mul] at hh
      apply (le_div_iff₀ (by norm_num : (0:ℝ) < ((2:ℕ):ℝ))).mpr
      rw [mul_comm]
      exact hh
    rw [fmean_product]
    change (3/2:ℝ)*(u-r/2) ≤ (∑ σ : Pivot, fmean (fun s : Signs => width (σ,s)))/(Fintype.card Pivot:ℝ)
    have hh := Finset.sum_le_sum (s := (univ : Finset Pivot)) (fun σ _ => one σ)
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
    have pos : (0:ℝ)<Fintype.card Pivot := by exact_mod_cast Fintype.card_pos
    apply (le_div_iff₀ pos).mpr
    rw [mul_comm]
    exact hh
  · have notAct : 2*u ≤ r := by
      have h : 2*b.factorization p ≤ OddSum.pivotVP n p := by omega
      dsimp [u,r]
      exact_mod_cast h
    exact (show (3/2:ℝ)*(u-r/2) ≤ 0 by linarith).trans
      (div_nonneg (Finset.sum_nonneg fun u _ => nonneg u) (by positivity))

end
end StrongRudin.FixedPivot.OddHandoff
namespace StrongRudin.FixedPivot.OddHandoff
open Real Finset StrongRudin.Archimedean StrongRudin
noncomputable section


def pairLo (i : Fin 6) : Fin 5 :=
  if i=0 ∨ i=1 ∨ i=2 then 0 else if i=3 ∨ i=4 then 1 else 2

def pairHi (i : Fin 6) : Fin 5 :=
  if i=0 then 1 else if i=1 ∨ i=3 then 2 else 3

def actualCollision (n : Fin 5 → ℕ) (p : ℕ) (i : Fin 6) : ℕ :=
  (natDist n (pairLo i) (pairHi i)).factorization p

private theorem pair_ord (i : Fin 6) : pairLo i < pairHi i := by
  revert i
  decide +kernel

/-- All ten actual differences are divided into the four pivot distances
and the six same-labelled nonpivot differences. -/
theorem valuation_partition_exact {n : Fin 5 → ℕ} (hn : StrictMono n) (p : ℕ) :
    (windowProductNat n).factorization p =
      OddSum.pivotVP n p + ∑ i, actualCollision n p i := by
  let c (i : Fin 6) := natDist n (pairLo i) (pairHi i)
  let d (i : Fin 4) := OddSum.pivotDistance n i
  have cp (i : Fin 6) : c i ≠ 0 := (Nat.sub_pos_of_lt (hn (pair_ord i))).ne'
  have dp (i : Fin 4) : d i ≠ 0 := (Nat.sub_pos_of_lt (hn (Fin.castSucc_lt_last i))).ne'
  have split : windowProductNat n = (∏ i, c i)*(∏ i, d i) := by
    rw [windowProduct_split hn,Fin.prod_univ_six,Fin.prod_univ_four]
    rfl
  rw [split, Nat.factorization_mul
    (Finset.prod_ne_zero_iff.mpr (fun i _ => cp i))
    (Finset.prod_ne_zero_iff.mpr (fun i _ => dp i)),
    Finsupp.add_apply,Nat.factorization_prod_apply (fun i _ => cp i),
    Nat.factorization_prod_apply (fun i _ => dp i),add_comm]
  rfl

/-- Raw width-preserving reorderings exchanging the one-label fiber with
each of the other two marked fibers. Ordinary branches have width zero.
The three-way mass equality is derived rather than given as a mean. -/
structure MarkTransport (width : PivotChoice → ℝ) (tag : PivotChoice → OddCharge.Label) where
  zeroPerm : PivotChoice ≃ PivotChoice
  polePerm : PivotChoice ≃ PivotChoice
  zeroLabel : ∀ u, tag u = .one ↔ tag (zeroPerm u) = .zero
  poleLabel : ∀ u, tag u = .one ↔ tag (polePerm u) = .pole
  zeroWidth : ∀ u, width (zeroPerm u) = width u
  poleWidth : ∀ u, width (polePerm u) = width u
  ordinary : ∀ u, tag u = .ordinary → width u = 0

theorem MarkTransport.one_third {width : PivotChoice → ℝ} {tag : PivotChoice → OddCharge.Label}
    (T : MarkTransport width tag) :
    fmean (fun u : PivotChoice => if tag u = .one then width u else 0) = fmean width/3 := by
  let charged (l : OddCharge.Label) := fun u : PivotChoice => if tag u=l then width u else 0
  have z : (∑ u, charged .one u) = ∑ u, charged .zero u := by
    calc
      _ = ∑ u, charged .zero (T.zeroPerm u) := by
        apply Finset.sum_congr rfl
        intro u _
        simp only [charged,T.zeroLabel u,T.zeroWidth u]
      _ = _ := T.zeroPerm.sum_comp _
  have p : (∑ u, charged .one u) = ∑ u, charged .pole u := by
    calc
      _ = ∑ u, charged .pole (T.polePerm u) := by
        apply Finset.sum_congr rfl
        intro u _
        simp only [charged,T.poleLabel u,T.poleWidth u]
      _ = _ := T.polePerm.sum_comp _
  have sum : (∑ u, width u) = (∑ u, charged .one u) +
      (∑ u, charged .zero u) + (∑ u, charged .pole u) := by
    rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro u _
    cases h : tag u
    · simp [charged,h,T.ordinary u h]
    all_goals simp [charged,h]
  rw [← z, ← p] at sum
  change fmean (charged .one) = fmean width/3
  unfold fmean
  rw [sum]
  ring

/-- All rational-place valuation data needed by the finite combinatorial
model. No expected width, expected loss, or independent scalar G field. -/
structure OddPlaceTable (n : Fin 5 → ℕ) (b p : ℕ) where
  width : PivotChoice → ℝ
  tag : PivotChoice → OddCharge.Label
  cost : PivotChoice → ℕ
  residue : Pivot → (Signs ≃ OriginalSigns)
  width_nonneg : ∀ u, 0 ≤ width u
  width_orders : ∀ σ s, OddSum.pivotVP n p < 2*b.factorization p →
    width (σ,s) = modelWidth n b p σ ((residue σ s).2)
  mark_transport : MarkTransport width tag
  integralWidth : PivotChoice → ℕ
  integralWidth_eq : ∀ u, OddSum.pivotVP n p ≤ 1 → (integralWidth u:ℝ) = width u
  cost_table : ∀ u, OddSum.pivotVP n p ≤ 1 →
    cost u ≤ OddCharge.twoStep (tag u) (integralWidth u) (OddSum.pivotVP n p + 1)
  zero_ordinary : ∀ u, OddSum.pivotVP n p ≤ 1 → integralWidth u = 0 → tag u = .ordinary
  large_cost : ∀ u, 2 ≤ OddSum.pivotVP n p → cost u ≤ 64
  endpoint : Pivot → Fin 6 → Fin 4
  remainders : Pivot → Fin 6 → Signs → ℕ
  pair_flip : ∀ σ i s, OddSum.pivotVP n p ≤ 1 →
    remainders σ i s + remainders σ i (OddCharge.flip (endpoint σ i) s) = actualCollision n p i
  clean_unramified : ∀ σ s, OddSum.pivotVP n p = 0 → (∑ i, remainders σ i s) = 0 →
    ∃ (r : OddCharge.SignFrame) (v : Fin 4 → Fin 4 → ℕ),
      (∀ i j, v i j = (2*b.factorization p)*OddCharge.equalEdge r i j) ∧
      integralWidth (σ,s) = OddCharge.range3 (v 0 1+v 2 3) (v 0 2+v 1 3) (v 0 3+v 1 2)
  clean_one_ramified : ∀ σ s, OddSum.pivotVP n p = 1 → (∑ i, remainders σ i s) = 0 →
    integralWidth (σ,s) = 0

private theorem signs_card : Fintype.card Signs = 16 := by
  rw [Fintype.card_pi]
  simp

private theorem mean_le_const {I : Type*} [Fintype I] [Nonempty I] {f : I → ℝ} {a : ℝ}
    (h : ∀ i, f i ≤ a) : fmean f ≤ a := by
  have hh := Finset.sum_le_sum (s := (univ : Finset I)) (fun i _ => h i)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  exact (div_le_iff₀ (by exact_mod_cast Fintype.card_pos : (0:ℝ) < Fintype.card I)).mpr
    (by simpa only [mul_comm] using hh)

theorem OddPlaceTable.mean_width {n : Fin 5 → ℕ} {b p : ℕ} (T : OddPlaceTable n b p) :
    (3/2:ℝ)*((b.factorization p:ℝ)-(OddSum.pivotVP n p:ℝ)/2) ≤ fmean T.width :=
  widthMean_bound T.width T.residue T.width_nonneg T.width_orders

theorem OddPlaceTable.mean_loss {n : Fin 5 → ℕ} {b p : ℕ} (T : OddPlaceTable n b p)
    (hn : StrictMono n) :
    fmean (fun u => (T.cost u:ℝ)/64) ≤
      3*((windowProductNat n).factorization p:ℝ)/8+(OddSum.pivotVP n p:ℝ)/8 := by
  let r := OddSum.pivotVP n p
  let l := (windowProductNat n).factorization p
  change _ ≤ 3*(l:ℝ)/8+(r:ℝ)/8
  have part : l = r + ∑ i, (actualCollision n p) i := valuation_partition_exact hn p
  have partR : (l:ℝ)=(r:ℝ)+↑(∑ i, (actualCollision n p) i) := by exact_mod_cast part
  by_cases large : 2 ≤ r
  · have heavy : fmean (fun u => (T.cost u:ℝ)/64) ≤ 1 :=
      mean_le_const fun u => (div_le_iff₀ (by norm_num : (0:ℝ)<64)).mpr
        (by exact_mod_cast T.large_cost u large)
    have h : (2:ℝ) ≤ r := by exact_mod_cast large
    have nonneg : 0 ≤ (↑(∑ i, (actualCollision n p) i):ℝ) := Nat.cast_nonneg _
    linarith only [heavy,h,partR,nonneg]
  · have small : r ≤ 1 := by omega
    rw [fmean_product]
    apply mean_le_const
    intro σ
    have he : r+1=1 ∨ r+1=2 := by omega
    have dirty (s : Signs) : T.cost (σ,s) ≤ 48 :=
      (T.cost_table (σ,s) small).trans (OddCharge.twoStep_integral_le _ _ _ he)
    have clean (s : Signs) (zero : (∑ i, T.remainders σ i s) = 0) :
        T.cost (σ,s) ≤ 32*r := by
      have base := T.cost_table (σ,s) small
      change T.cost (σ,s) ≤ OddCharge.twoStep (T.tag (σ,s)) (T.integralWidth (σ,s)) (r+1) at base
      rcases (show r=0 ∨ r=1 by omega) with z|o
      · obtain ⟨sg,m,hcl,hwidth⟩ := T.clean_unramified σ s z zero
        rw [z] at base
        have nul := OddCharge.clean_unramified_loss_zero sg (b.factorization p) m
          (T.tag (σ,s)) hcl (T.integralWidth (σ,s)) hwidth (T.zero_ordinary (σ,s) small)
        exact (base.trans_eq nul).trans (Nat.zero_le _)
      · have ind := T.clean_one_ramified σ s o zero
        rw [o,ind,T.zero_ordinary (σ,s) small ind,OddCharge.zero_width_cost.2] at base
        rw [o]
        exact base
    have N := OddCharge.finite_sign_loss_count (T.endpoint σ) (T.remainders σ) (actualCollision n p) r
      (fun s => T.cost (σ,s)) (fun i s => T.pair_flip σ i s small) dirty clean
    have cast : (∑ s : Signs, (T.cost (σ,s):ℝ)) ≤
        512*(r:ℝ)+384*(↑(∑ i, (actualCollision n p) i):ℝ) := by exact_mod_cast N
    unfold fmean
    rw [signs_card]
    rw [show (∑ s : Signs, (T.cost (σ,s):ℝ)/64) =
          (∑ s : Signs, (T.cost (σ,s):ℝ))/64 by simp only [div_eq_mul_inv,Finset.sum_mul]]
    linarith only [cast,partR]

end
end StrongRudin.FixedPivot.OddHandoff
namespace StrongRudin.FixedPivot.OddHandoff
open Real Finset StrongRudin.Archimedean StrongRudin
noncomputable section

variable {F P : Type*} [Field F] [Fintype P]
variable {n : Fin 5 → ℕ} {x : Fin 5 → ℤ}

private theorem real_fmean_mono {I : Type*} [Fintype I] {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    fmean f ≤ fmean g :=
  div_le_div_of_nonneg_right (sum_le_sum (fun i _ => h i)) (by positivity)

private theorem real_fmean_mul {I : Type*} [Fintype I] (a : ℝ) (f : I → ℝ) :
    fmean (fun i => a*f i) = a*fmean f := by
  simp only [fmean,← Finset.mul_sum,mul_div_assoc]

private theorem real_fmean_sub {I : Type*} [Fintype I] (f g : I → ℝ) :
    fmean (fun i => f i-g i) = fmean f-fmean g := by
  simp only [fmean,Finset.sum_sub_distrib,sub_div]

def oddNetAt (Z : CommonPlaceList F P) (v : P) (y : F×F) : ℝ :=
  Z.payoff y v - 2*(Z.c y v/3)

def oddRow (D : Lifts F n x) (Z : CommonPlaceList F P) (v : P) (u : PivotChoice) : ℝ :=
  let p := liftIndex u
  phases D.j (fun t => phases D.j (fun s => oddNetAt Z v (stepPair (D.r' p t) s)) (D.s' p t)) (D.s p)

/-- The marked-label coefficient is .042 before averaging over the
three initial labels. The actual row payoff is in ordinary log units. -/
def RowBound (D : Lifts F n x) (Z : CommonPlaceList F P) (v : P) {b : ℕ}
    (T : OddPlaceTable n b (Z.p v)) : Prop :=
  ∀ u : PivotChoice,
    (0.042*(if T.tag u = .one then T.width u else 0)-(T.cost u:ℝ)/64) *
      log (Z.p v:ℝ) ≤ oddRow D Z v u

def placeLower (n : Fin 5 → ℕ) (b p : ℕ) : ℝ :=
  0.021*((b.factorization p:ℝ)-(OddSum.pivotVP n p:ℝ)/2) -
    3*((windowProductNat n).factorization p:ℝ)/8-(OddSum.pivotVP n p:ℝ)/8

omit [Fintype P] in
theorem weighted_place_lower (D : Lifts F n x) (Z : CommonPlaceList F P)
    (v : P) {b : ℕ} (hn : StrictMono n) (pPrime : Nat.Prime (Z.p v))
    (T : OddPlaceTable n b (Z.p v)) (rows : RowBound D Z v T) :
    placeLower n b (Z.p v)*log (Z.p v:ℝ) ≤ finalPivotMean D (oddNetAt Z v) := by
  let L : ℝ := log (Z.p v:ℝ)
  let marked := fun u : PivotChoice => if T.tag u = .one then T.width u else 0
  let c := fun u : PivotChoice => (T.cost u:ℝ)/64
  have lp : 0 ≤ L := log_nonneg (by exact_mod_cast pPrime.one_lt.le)
  have f : fmean (fun u => (0.042*marked u-c u)*L) ≤ fmean (oddRow D Z v) :=
    real_fmean_mono rows
  have eq : fmean (fun u => (0.042*marked u-c u)*L) =
      (0.014*fmean T.width-fmean c)*L := by
    conv_lhs =>
      arg 1
      ext u
      rw [mul_comm _ L]
    rw [real_fmean_mul,real_fmean_sub,real_fmean_mul]
    have share : fmean marked = fmean T.width/3 := T.mark_transport.one_third
    rw [share]
    ring
  rw [eq] at f
  have lower : placeLower n b (Z.p v) ≤ 0.014*fmean T.width-fmean c :=
    OddSum.pointwise_payoff_lower T.mean_width (T.mean_loss hn) le_rfl
  exact (mul_le_mul_of_nonneg_right lower lp).trans f

private theorem canonical_G_net (D : Lifts F n x) (Z : CommonPlaceList F P) :
    finalPivotMean D Z.terms.Gfun =
      ∑ v : P with Z.p v ≠ 2, Z.mass v*finalPivotMean D (oddNetAt Z v) := by
  let A := (univ : Finset P).filter (fun v => Z.p v ≠ 2)
  have eq (y : F×F) :
      Z.terms.Gfun y = ∑ v ∈ A, Z.mass v*oddNetAt Z v y := by
    change (∑ v ∈ A, Z.mass v*Z.payoff y v)-2*(∑ v ∈ A, Z.mass v*(Z.c y v/3)) = _
    rw [Finset.mul_sum,←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro v _
    unfold oddNetAt
    ring
  rw [show Z.terms.Gfun = (fun y => ∑ v ∈ A, Z.mass v*oddNetAt Z v y) from funext eq,
    finalPivotMean_sum]
  simp only [finalPivotMean_mul]
  rfl

def primeFiberG (D : Lifts F n x) (Z : CommonPlaceList F P) (p : ℕ) : ℝ :=
  ∑ v : P with Z.p v=p, Z.mass v*finalPivotMean D (oddNetAt Z v)

private theorem canonical_G_primeFibers (D : Lifts F n x) (Z : CommonPlaceList F P) :
    finalPivotMean D Z.terms.Gfun = ∑ p ∈ oddPrimeImage Z, primeFiberG D Z p := by
  rw [canonical_G_net]
  let A := (univ : Finset P).filter (fun v => Z.p v ≠ 2)
  let f := fun v : P => Z.mass v*finalPivotMean D (oddNetAt Z v)
  have maps (v : P) (m : v ∈ A) : Z.p v ∈ oddPrimeImage Z :=
    Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp m).2,Finset.mem_image_of_mem _ (mem_univ _)⟩
  have reindex := Finset.sum_fiberwise_of_maps_to maps f
  refine reindex.symm.trans (Finset.sum_congr rfl fun p hp => ?_)
  have ne := Finset.ne_of_mem_erase hp
  have eq : A.filter (fun v => Z.p v=p) = (univ : Finset P).filter (fun v => Z.p v=p) := by
    ext v
    simp only [A,Finset.mem_filter,Finset.mem_univ,true_and]
    exact ⟨fun h => h.2,fun e => ⟨fun h => ne (e.symm.trans h),e⟩⟩
  change (∑ v ∈ A.filter (fun v => Z.p v=p), f v) =
    ∑ v ∈ (univ : Finset P).filter (fun v => Z.p v=p), f v
  rw [eq]

/-- Odd conjunct at the very SAME canonical G used by the pointwise
spectral adapter. Remaining local inputs name actual branch/valuation
data; this theorem does not build the number-field places or their towers. -/
theorem odd_at_common_places {q a : ℤ} (hn : StrictMono n) (hx : ∀ i, 0 < x i)
    (hit : ∀ i, (x i)^2 = a+q*(n i:ℤ)) (cp : IsCoprime a q) (dv : (8:ℤ) ∣ q)
    (D : Lifts F n x) (Z : CommonPlaceList F P)
    (prime : ∀ v, Nat.Prime (Z.p v)) (mass_nonneg : ∀ v, 0 ≤ Z.mass v)
    (fiber_one : ∀ p ∈ oddPrimeImage Z, (∑ v : P with Z.p v=p, Z.mass v)=1)
    (support : OddSum.arithmeticSupport (x 4).toNat n ⊆ oddPrimeImage Z)
    (T : ∀ v, Z.p v ≠ 2 → OddPlaceTable n (x 4).toNat (Z.p v))
    (rows : ∀ v (hv : Z.p v ≠ 2), RowBound D Z v (T v hv)) :
    0.021*(progressionLogRoot q a (n 4)-pivotLog (fun i => (n i:ℝ))/2) -
      3*log (oddComplement (windowProductNat n):ℝ)/8 -
      pivotLog (fun i => (n i:ℝ))/8 ≤ finalPivotMean D Z.terms.Gfun := by
  let b := (x 4).toNat
  let S := oddPrimeImage Z
  let normalized := fun p : ℕ => primeFiberG D Z p/log (p:ℝ)
  have bp : 0 < b := by have := hx 4; omega
  have root : (b:ℤ)^2=q*(n 4:ℤ)+a := by
    dsimp [b]
    rw [Int.toNat_of_nonneg (hx 4).le,hit,add_comm]
  have places (p : ℕ) (mem : p ∈ S) : Nat.Prime p ∧ p ≠ 2 := by
    obtain ⟨ne,im⟩ := Finset.mem_erase.mp mem
    obtain ⟨v,_,eq⟩ := Finset.mem_image.mp im
    exact ⟨eq ▸ prime v,ne⟩
  have logpos (p : ℕ) (mem : p ∈ S) : 0 < log (p:ℝ) :=
    log_pos (by exact_mod_cast (places p mem).1.one_lt)
  have sumG : finalPivotMean D Z.terms.Gfun = ∑ p ∈ S, normalized p*log (p:ℝ) := by
    rw [canonical_G_primeFibers]
    exact Finset.sum_congr rfl fun p hp => (div_mul_cancel₀ _ (logpos p hp).ne').symm
  have lower (p : ℕ) (hp : p ∈ S) : placeLower n b p ≤ normalized p := by
    have ne := (places p hp).2
    apply (le_div_iff₀ (logpos p hp)).mpr
    calc
      placeLower n b p*log (p:ℝ) =
          ∑ v : P with Z.p v=p, Z.mass v*(placeLower n b p*log (p:ℝ)) := by
        rw [← Finset.sum_mul,fiber_one p hp,one_mul]
      _ ≤ primeFiberG D Z p := by
        apply Finset.sum_le_sum
        intro v hv
        have eq := (Finset.mem_filter.mp hv).2
        have no : Z.p v ≠ 2 := fun z => ne (eq.symm.trans z)
        have h := weighted_place_lower D Z v hn (prime v) (T v no) (rows v no)
        rw [eq] at h
        exact mul_le_mul_of_nonneg_left h (mass_nonneg v)
  obtain ⟨cb,cV,cD⟩ := OddSum.arithmeticSupport_covers b n
  exact OddSum.odd_of_local_prime_bounds bp cp dv root hn places (cb.trans support) (cV.trans support)
    (fun i => (cD i).trans support)
    (fun p => (3/2)*((b.factorization p:ℝ)-(OddSum.pivotVP n p:ℝ)/2))
    (fun p => 3*((windowProductNat n).factorization p:ℝ)/8+(OddSum.pivotVP n p:ℝ)/8)
    normalized _ sumG (fun _ _ => le_rfl) (fun _ _ => le_rfl)
    (fun p hp => by
      have h := lower p hp
      dsimp [placeLower] at h
      linarith only [h])

end
end StrongRudin.FixedPivot.OddHandoff

#print axioms StrongRudin.FixedPivot.OddHandoff.valuation_partition_exact
#print axioms StrongRudin.FixedPivot.OddHandoff.MarkTransport.one_third
#print axioms StrongRudin.FixedPivot.OddHandoff.OddPlaceTable.mean_width
#print axioms StrongRudin.FixedPivot.OddHandoff.OddPlaceTable.mean_loss
#print axioms StrongRudin.FixedPivot.OddHandoff.weighted_place_lower
#print axioms StrongRudin.FixedPivot.OddHandoff.odd_at_common_places
