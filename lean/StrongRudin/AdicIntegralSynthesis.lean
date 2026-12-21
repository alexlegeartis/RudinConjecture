import Mathlib.RingTheory.AdicCompletion.Basic
import Mathlib.Tactic.Ring

namespace StrongRudin

/-- If a fixed finite list generates modulo one power of p, successive
corrections and completeness of the coefficient ring give an exact
integral expansion. The target only needs to be separated. -/
theorem adic_integral_synthesis {A B ι : Type*} [CommRing A] [CommRing B] [Fintype ι]
    (f : A →+* B) (p : A) (basis : ι → B)
    [IsPrecomplete (Ideal.span {p}) A] [IsHausdorff (Ideal.span {f p}) B]
    (step : ∀ x : B, ∃ (c : ι → A) (r : B), x=(∑ i, f (c i)*basis i)+f p*r)
    (x : B) :
    ∃ c : ι → A, x=∑ i, f (c i)*basis i := by
  classical
  let I : Ideal A := Ideal.span {p}
  let J : Ideal B := Ideal.span {f p}
  let c (y : B) := (step y).choose
  let tail (y : B) := (step y).choose_spec.choose
  have H (y : B) : y=(∑ i, f (c y i)*basis i)+f p*tail y := (step y).choose_spec.choose_spec
  let r (n : ℕ) := tail^[n] x
  let a (n : ℕ) (i : ι) := ∑ j ∈ Finset.range n, p^j*c (r j) i
  have ar (n : ℕ) (i : ι) : a (n+1) i=a n i+p^n*c (r n) i := Finset.sum_range_succ ..
  have id (n : ℕ) : x=(∑ i, f (a n i)*basis i)+(f p)^n*r n := by
    induction n with
    | zero => simp [a,r]
    | succ n ih =>
      simp only [ar,map_add,map_mul,map_pow,add_mul,Finset.sum_add_distrib]
      simp only [mul_assoc,← Finset.mul_sum]
      rw [show r (n+1)=tail (r n) from Function.iterate_succ_apply' ..,pow_succ]
      calc
        x = (∑ i, f (a n i)*basis i)+(f p)^n*r n := ih
        _ = (∑ i, f (a n i)*basis i)+(f p)^n*((∑ i, f (c (r n) i)*basis i)+f p*tail (r n)) :=
          congrArg (fun y => (∑ i, f (a n i)*basis i)+(f p)^n*y) (H (r n))
        _ = _ := by ring
  have P (i j : ℕ) (h : i≤j) (z : A) : p^j*z ∈ I^i := by
    have hp : p∈I := Ideal.subset_span (by simp)
    exact (Ideal.pow_le_pow_right h) (Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp _))
  have C (i : ι) {m n : ℕ} (h : m≤n) : a m i ≡ a n i [SMOD (I^m • ⊤ : Submodule A A)] := by
    rw [SModEq.sub_mem,← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one]
    induction n,h using Nat.le_induction with
    | base => simp
    | succ n h ih =>
      rw [ar,sub_add_eq_sub_sub]
      exact Ideal.sub_mem _ ih (P m n h _)
  have L (i : ι) : ∃ z : A, ∀ n, a n i ≡ z [SMOD (I^n • ⊤ : Submodule A A)] :=
    IsPrecomplete.prec' (I := I) (fun n => a n i) (fun {_ _} h => C i h)
  choose z hz using L
  refine ⟨z,(IsHausdorff.eq_iff_smodEq (I := J)).2 ?_⟩
  intro n
  rw [SModEq.sub_mem,← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one]
  have E : x-(∑ i, f (z i)*basis i) =
      (∑ i, f (a n i-z i)*basis i)+(f p)^n*r n := by
    rw [id n]
    simp only [map_sub,sub_mul,Finset.sum_sub_distrib]
    ring
  rw [E]
  apply Ideal.add_mem
  · apply (J^n).sum_mem
    intro i _
    have M := hz i n
    rw [SModEq.sub_mem,← Ideal.one_eq_top,Ideal.smul_eq_mul,mul_one,
      show I=Ideal.span {p} from rfl,Ideal.span_singleton_pow] at M
    obtain ⟨d,hd⟩ := Ideal.mem_span_singleton.mp M
    rw [hd,map_mul,map_pow,show J=Ideal.span {f p} from rfl,Ideal.span_singleton_pow]
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (Ideal.subset_span (by simp)))
  · have hp : f p∈J := Ideal.subset_span (by simp)
    exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hp n)

#print axioms StrongRudin.adic_integral_synthesis

end StrongRudin
