import StrongRudin.SignDimension
import Mathlib.Data.Fintype.Sum

/-! The polynomial columns and the choice of odd signs. The proof
uses elementary interpolation and extension of an independent family. -/
noncomputable section
namespace StrongRudin.RootData
open Finset Submodule

private def eval {n : ℕ} (c : Fin n → ℝ) (x : ℝ) : ℝ :=
  ∑ j, c j * x ^ j.val

private theorem eval_cons {n : ℕ} (c : Fin (n+1) → ℝ) (x : ℝ) :
    eval c x = c 0 + x * eval (fun j : Fin n => c j.succ) x := by
  unfold eval
  rw [Fin.sum_univ_succ]
  simp only [Fin.val_zero,pow_zero,mul_one,Fin.val_succ,pow_succ,mul_sum]
  congr 1
  exact sum_congr rfl fun _ _ => by ring

private theorem eval_zero {n : ℕ} {c : Fin n → ℝ} (hc : ∀ i, c i = 0) (x : ℝ) :
    eval c x = 0 := by simp [eval,hc]

/-- Divided difference at t, obtained by peeling off the constant term.
If it vanishes coefficientwise, only the constant term can remain. -/
private theorem divided {n : ℕ} (c : Fin (n+1) → ℝ) (t : ℝ) :
    ∃ b : Fin n → ℝ, (∀ x, eval c x - eval c t = (x-t)*eval b x) ∧
      ((∀ j, b j = 0) → ∀ j : Fin n, c j.succ = 0) := by
  induction n with
  | zero =>
    refine ⟨Fin.elim0,fun x => ?_,fun _ j => Fin.elim0 j⟩
    simp [eval]
  | succ n ih =>
    let p : Fin (n+1) → ℝ := fun i => c i.succ
    obtain ⟨b,eq,ker⟩ := ih p
    refine ⟨Fin.cons (eval p t) b,?_,?_⟩
    · intro x
      rw [eval_cons c x,eval_cons c t,eval_cons (Fin.cons _ _)]
      simp only [Fin.cons_zero,Fin.cons_succ]
      change c 0 + x * eval p x - (c 0 + t * eval p t) = _
      have e := congrArg (fun z : ℝ => x*z) (eq x)
      linarith only [e]
    · intro h
      have hz : eval p t = 0 := by simpa using h 0
      have tail := ker fun j => by simpa using h j.succ
      rw [eval_cons,eval_zero tail] at hz
      intro j
      change p j = 0
      refine Fin.cases ?_ tail j
      simpa using hz

private theorem interpolation {n : ℕ} (c x : Fin n → ℝ) (inj : Function.Injective x)
    (vanish : ∀ i, eval c (x i) = 0) : ∀ j, c j = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    obtain ⟨b,hb,ker⟩ := divided c (x 0)
    have tail := ker (ih b (fun i => x i.succ) (inj.comp (Fin.succ_injective n)) (by
      intro i
      have ne : x i.succ - x 0 ≠ 0 := sub_ne_zero.mpr (inj.ne (Fin.succ_ne_zero _))
      have h := hb (x i.succ)
      rw [vanish,vanish,sub_zero] at h
      exact (mul_eq_zero.mp h.symm).resolve_left ne))
    intro j
    refine Fin.cases ?_ tail j
    have z := vanish 0
    rw [eval_cons, eval_zero tail] at z
    simpa using z

variable {K : ℕ} {q a : ℤ} (d : RootData K q a)

def polyColumn (j : Fin 6) (i : Fin K) : ℝ :=
  (d.x i:ℝ) * (d.n i:ℝ)^j.val

/-- The six weighted Vandermonde columns are independent on the first
six rows, hence also on the full list. -/
theorem poly_independent (hk : 6 ≤ K) : LinearIndependent ℝ d.polyColumn := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  let u : Fin 6 → Fin K := Fin.castLE hk
  let nodes : Fin 6 → ℝ := fun i => (d.n (u i):ℝ)
  have inj : Function.Injective nodes := by
    intro i j e
    dsimp [nodes] at e
    have hn : d.n (u i) = d.n (u j) := by exact_mod_cast e
    exact Fin.ext (congrArg (fun i : Fin K => i.val) (d.inc.injective hn))
  apply interpolation c nodes inj
  intro i
  have h := congrFun hc (u i)
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,polyColumn,Pi.zero_apply] at h
  have hp : (0:ℝ) < d.x (u i) := by exact_mod_cast d.pos (u i)
  apply (mul_eq_zero.mp (show (d.x (u i):ℝ) * eval c (nodes i) = 0 from ?_)).resolve_left hp.ne'
  rw [← h]
  unfold eval
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by dsimp [nodes];ring

def combined : Fin 6 ⊕ ℕ → Fin K → ℝ := Sum.elim d.polyColumn d.column

def selected (S : Finset ℕ) : Set (Fin 6 ⊕ ℕ) :=
  Set.range Sum.inl ∪ Sum.inr '' (S : Set ℕ)

/-- Extend the six prescribed columns by exactly K-11 odd signs.
All K-5 columns are independent on the original rows. -/
theorem minor_columns (hk : 249 ≤ K) (coarse : K ≤ 8*d.Q.primeFactors.card) :
    ∃ S : Finset ℕ, S ⊆ d.oddFactors ∧ S.card = K-11 ∧
      LinearIndepOn ℝ d.combined (selected S) := by
  classical
  have seed : LinearIndepOn ℝ d.combined (Set.range Sum.inl) :=
    (linearIndepOn_range_iff Sum.inl_injective d.combined).mpr (d.poly_independent (by omega))
  obtain ⟨B,sub,start,gen,ind⟩ := exists_linearIndepOn_extension seed
    (show Set.range Sum.inl ⊆ selected d.oddFactors from Set.subset_union_left)
  let T := d.oddFactors.filter (fun p => Sum.inr p ∈ B)
  let v : Fin 6 ⊕ T → Fin K → ℝ :=
    Sum.elim d.polyColumn (fun p => d.column p)
  have spanT : d.combined '' B ⊆ Set.range v := by
    rintro _ ⟨j,hj,rfl⟩
    rcases j with j|p
    · exact ⟨Sum.inl j,rfl⟩
    · have hp : p ∈ d.oddFactors := by
        have := sub hj
        simpa [selected] using this
      exact ⟨Sum.inr ⟨p,mem_filter.mpr ⟨hp,hj⟩⟩,rfl⟩
  have contains (p) (hp : p ∈ d.oddFactors) : d.column p ∈ span ℝ (Set.range v) := by
    apply Submodule.span_mono spanT
    exact gen ⟨Sum.inr p,Or.inr ⟨p,hp,rfl⟩,rfl⟩
  have rank := d.spanning_bound hk coarse v contains
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe] at rank
  obtain ⟨S,st,sc⟩ := exists_subset_card_eq (show K-11 ≤ T.card by omega)
  refine ⟨S,st.trans (filter_subset _ _),sc,ind.mono ?_⟩
  rintro x (hx|⟨p,hp,rfl⟩)
  · exact start hx
  · exact (mem_filter.mp (st hp)).2

end StrongRudin.RootData
